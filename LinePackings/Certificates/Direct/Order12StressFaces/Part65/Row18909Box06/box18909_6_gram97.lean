module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram96_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_6_gram97_run0 : Option (Grid 12) := box18909_6_gram97_run0Rows.map Grid.ofRows
private theorem box18909_6_gram97_run0_eq : (box18909_6_gram96_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_6_gram97_run0 := by decide +kernel

private theorem box18909_6_gram97_run : box18909_6_gram96_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_6_gram97_run0 :=
  box18909_6_gram97_run0_eq

private def box18909_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_run0 0 0 5 9 (126468059510591) false).map Grid.toRows)
private def box18909_6_gram97_left : Option (Grid 12) := box18909_6_gram97_leftRows.map Grid.ofRows
private theorem box18909_6_gram97_left_eq : splitChild? row18909Orientation.signs box18909_6_gram97_run0 0 0 5 9 (126468059510591) false = box18909_6_gram97_left := by decide +kernel

private def box18909_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_run0 0 0 5 9 (126468059510591) true).map Grid.toRows)
private def box18909_6_gram97_right : Option (Grid 12) := box18909_6_gram97_rightRows.map Grid.ofRows
private theorem box18909_6_gram97_right_eq : splitChild? row18909Orientation.signs box18909_6_gram97_run0 0 0 5 9 (126468059510591) true = box18909_6_gram97_right := by decide +kernel

private theorem box18909_6_gram98_run : box18909_6_gram97_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram97_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram97_left

private def box18909_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_left 0 0 1 9 (78835787577713) false).map Grid.toRows)
private def box18909_6_gram98_left : Option (Grid 12) := box18909_6_gram98_leftRows.map Grid.ofRows
private theorem box18909_6_gram98_left_eq : splitChild? row18909Orientation.signs box18909_6_gram97_left 0 0 1 9 (78835787577713) false = box18909_6_gram98_left := by decide +kernel

private def box18909_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_left 0 0 1 9 (78835787577713) true).map Grid.toRows)
private def box18909_6_gram98_right : Option (Grid 12) := box18909_6_gram98_rightRows.map Grid.ofRows
private theorem box18909_6_gram98_right_eq : splitChild? row18909Orientation.signs box18909_6_gram97_left 0 0 1 9 (78835787577713) true = box18909_6_gram98_right := by decide +kernel

private theorem box18909_6_gram99_run : box18909_6_gram98_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram98_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram98_left

private def box18909_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram98_left 0 0 3 9 (-159796477886777) false).map Grid.toRows)
private def box18909_6_gram99_left : Option (Grid 12) := box18909_6_gram99_leftRows.map Grid.ofRows
private theorem box18909_6_gram99_left_eq : splitChild? row18909Orientation.signs box18909_6_gram98_left 0 0 3 9 (-159796477886777) false = box18909_6_gram99_left := by decide +kernel

private def box18909_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram98_left 0 0 3 9 (-159796477886777) true).map Grid.toRows)
private def box18909_6_gram99_right : Option (Grid 12) := box18909_6_gram99_rightRows.map Grid.ofRows
private theorem box18909_6_gram99_right_eq : splitChild? row18909Orientation.signs box18909_6_gram98_left 0 0 3 9 (-159796477886777) true = box18909_6_gram99_right := by decide +kernel

private def box18909_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram99_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_6_gram100_run0 : Option (Grid 12) := box18909_6_gram100_run0Rows.map Grid.ofRows
private theorem box18909_6_gram100_run0_eq : (box18909_6_gram99_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_6_gram100_run0 := by decide +kernel

private theorem box18909_6_gram100_run : box18909_6_gram99_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_6_gram100_run0 :=
  box18909_6_gram100_run0_eq

def box18909_6_gram100 : Tree 12 := .close 1 0x9043
private theorem box18909_6_gram100_checked : box18909_6_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram100_run (by decide +kernel)

private theorem box18909_6_gram101_run : box18909_6_gram99_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram99_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram99_right

private def box18909_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram99_right 0 0 5 9 (91923936083676) false).map Grid.toRows)
private def box18909_6_gram101_left : Option (Grid 12) := box18909_6_gram101_leftRows.map Grid.ofRows
private theorem box18909_6_gram101_left_eq : splitChild? row18909Orientation.signs box18909_6_gram99_right 0 0 5 9 (91923936083676) false = box18909_6_gram101_left := by decide +kernel

private def box18909_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram99_right 0 0 5 9 (91923936083676) true).map Grid.toRows)
private def box18909_6_gram101_right : Option (Grid 12) := box18909_6_gram101_rightRows.map Grid.ofRows
private theorem box18909_6_gram101_right_eq : splitChild? row18909Orientation.signs box18909_6_gram99_right 0 0 5 9 (91923936083676) true = box18909_6_gram101_right := by decide +kernel

private def box18909_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram101_left.bind (run row18909Orientation.signs 22 0xa1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_6_gram102_run0 : Option (Grid 12) := box18909_6_gram102_run0Rows.map Grid.ofRows
private theorem box18909_6_gram102_run0_eq : (box18909_6_gram101_left.bind (run row18909Orientation.signs 22 0xa1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195)) = box18909_6_gram102_run0 := by decide +kernel

private theorem box18909_6_gram102_run : box18909_6_gram101_left.bind (run row18909Orientation.signs 22 0xa1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195) = box18909_6_gram102_run0 :=
  box18909_6_gram102_run0_eq

private def box18909_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram102_run0 0 0 1 9 (49449947831845) false).map Grid.toRows)
private def box18909_6_gram102_left : Option (Grid 12) := box18909_6_gram102_leftRows.map Grid.ofRows
private theorem box18909_6_gram102_left_eq : splitChild? row18909Orientation.signs box18909_6_gram102_run0 0 0 1 9 (49449947831845) false = box18909_6_gram102_left := by decide +kernel

private def box18909_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram102_run0 0 0 1 9 (49449947831845) true).map Grid.toRows)
private def box18909_6_gram102_right : Option (Grid 12) := box18909_6_gram102_rightRows.map Grid.ofRows
private theorem box18909_6_gram102_right_eq : splitChild? row18909Orientation.signs box18909_6_gram102_run0 0 0 1 9 (49449947831845) true = box18909_6_gram102_right := by decide +kernel

private def box18909_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram102_left.bind (run row18909Orientation.signs 32 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a951905150316390213061203210539792a5a1952153605275a16591a291a971a951925190515031213061203210539772a5a19561942153605275a17591659154914391a971a2516120))).map Grid.toRows)
private def box18909_6_gram103_run0 : Option (Grid 12) := box18909_6_gram103_run0Rows.map Grid.ofRows
private theorem box18909_6_gram103_run0_eq : (box18909_6_gram102_left.bind (run row18909Orientation.signs 32 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a951905150316390213061203210539792a5a1952153605275a16591a291a971a951925190515031213061203210539772a5a19561942153605275a17591659154914391a971a2516120)) = box18909_6_gram103_run0 := by decide +kernel

private def box18909_6_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram103_run0.bind (run row18909Orientation.signs 32 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a9519051503163902130))).map Grid.toRows)
private def box18909_6_gram103_run32 : Option (Grid 12) := box18909_6_gram103_run32Rows.map Grid.ofRows
private theorem box18909_6_gram103_run32_eq : (box18909_6_gram103_run0.bind (run row18909Orientation.signs 32 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a9519051503163902130)) = box18909_6_gram103_run32 := by decide +kernel

private def box18909_6_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram103_run32.bind (run row18909Orientation.signs 20 0x503121303210a3975397756363727691a9716152653275a172a12130321021538143637221303210))).map Grid.toRows)
private def box18909_6_gram103_run64 : Option (Grid 12) := box18909_6_gram103_run64Rows.map Grid.ofRows
private theorem box18909_6_gram103_run64_eq : (box18909_6_gram103_run32.bind (run row18909Orientation.signs 20 0x503121303210a3975397756363727691a9716152653275a172a12130321021538143637221303210)) = box18909_6_gram103_run64 := by decide +kernel

private theorem box18909_6_gram103_run : box18909_6_gram102_left.bind (run row18909Orientation.signs 84 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a951905150316390213061203210539792a5a1952153605275a16591a291a971a951925190515031213061203210539772a5a19561942153605275a17591659154914391a971a2516120) = box18909_6_gram103_run64 :=
  run_from_eq row18909Orientation.signs 32 52 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a951905150316390213061203210539792a5a1952153605275a16591a291a971a951925190515031213061203210539772a5a19561942153605275a17591659154914391a971a2516120 box18909_6_gram103_run0_eq (run_from_eq row18909Orientation.signs 32 20 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a9519051503163902130 box18909_6_gram103_run32_eq (box18909_6_gram103_run64_eq))

private def box18909_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram103_run64 0 0 3 9 (-136507749586644) false).map Grid.toRows)
private def box18909_6_gram103_left : Option (Grid 12) := box18909_6_gram103_leftRows.map Grid.ofRows
private theorem box18909_6_gram103_left_eq : splitChild? row18909Orientation.signs box18909_6_gram103_run64 0 0 3 9 (-136507749586644) false = box18909_6_gram103_left := by decide +kernel

private def box18909_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram103_run64 0 0 3 9 (-136507749586644) true).map Grid.toRows)
private def box18909_6_gram103_right : Option (Grid 12) := box18909_6_gram103_rightRows.map Grid.ofRows
private theorem box18909_6_gram103_right_eq : splitChild? row18909Orientation.signs box18909_6_gram103_run64 0 0 3 9 (-136507749586644) true = box18909_6_gram103_right := by decide +kernel

private def box18909_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram103_left.bind (run row18909Orientation.signs 16 0x86baa6b8a8b6a8958695859398536532a6918531617063975397819370938541))).map Grid.toRows)
private def box18909_6_gram104_run0 : Option (Grid 12) := box18909_6_gram104_run0Rows.map Grid.ofRows
private theorem box18909_6_gram104_run0_eq : (box18909_6_gram103_left.bind (run row18909Orientation.signs 16 0x86baa6b8a8b6a8958695859398536532a6918531617063975397819370938541)) = box18909_6_gram104_run0 := by decide +kernel

private theorem box18909_6_gram104_run : box18909_6_gram103_left.bind (run row18909Orientation.signs 16 0x86baa6b8a8b6a8958695859398536532a6918531617063975397819370938541) = box18909_6_gram104_run0 :=
  box18909_6_gram104_run0_eq

def box18909_6_gram104 : Tree 12 := .close 16 0x86baa6b8a8b6a8958695859398536532a6918531617063975397819370938541
private theorem box18909_6_gram104_checked : box18909_6_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram104_run (by decide +kernel)

private def box18909_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram103_right.bind (run row18909Orientation.signs 32 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a052653285912130321063959853215365328591213032106395985321536532859143802130321063959853215381436532405185415431438021303210639521534051543121303210))).map Grid.toRows)
private def box18909_6_gram105_run0 : Option (Grid 12) := box18909_6_gram105_run0Rows.map Grid.ofRows
private theorem box18909_6_gram105_run0_eq : (box18909_6_gram103_right.bind (run row18909Orientation.signs 32 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a052653285912130321063959853215365328591213032106395985321536532859143802130321063959853215381436532405185415431438021303210639521534051543121303210)) = box18909_6_gram105_run0 := by decide +kernel

private def box18909_6_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram105_run0.bind (run row18909Orientation.signs 31 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a0526532859121303210))).map Grid.toRows)
private def box18909_6_gram105_run32 : Option (Grid 12) := box18909_6_gram105_run32Rows.map Grid.ofRows
private theorem box18909_6_gram105_run32_eq : (box18909_6_gram105_run0.bind (run row18909Orientation.signs 31 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a0526532859121303210)) = box18909_6_gram105_run32 := by decide +kernel

private theorem box18909_6_gram105_run : box18909_6_gram103_right.bind (run row18909Orientation.signs 63 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a052653285912130321063959853215365328591213032106395985321536532859143802130321063959853215381436532405185415431438021303210639521534051543121303210) = box18909_6_gram105_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a052653285912130321063959853215365328591213032106395985321536532859143802130321063959853215381436532405185415431438021303210639521534051543121303210 box18909_6_gram105_run0_eq (box18909_6_gram105_run32_eq)

private def box18909_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram105_run32 0 0 5 9 (74651874370219) false).map Grid.toRows)
private def box18909_6_gram105_left : Option (Grid 12) := box18909_6_gram105_leftRows.map Grid.ofRows
private theorem box18909_6_gram105_left_eq : splitChild? row18909Orientation.signs box18909_6_gram105_run32 0 0 5 9 (74651874370219) false = box18909_6_gram105_left := by decide +kernel

private def box18909_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram105_run32 0 0 5 9 (74651874370219) true).map Grid.toRows)
private def box18909_6_gram105_right : Option (Grid 12) := box18909_6_gram105_rightRows.map Grid.ofRows
private theorem box18909_6_gram105_right_eq : splitChild? row18909Orientation.signs box18909_6_gram105_run32 0 0 5 9 (74651874370219) true = box18909_6_gram105_right := by decide +kernel

private def box18909_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram105_left.bind (run row18909Orientation.signs 31 0xa680a86086baa6b8a8b6a6958695986586538543a05260526532a891a6918591a291a971a9514351a031603154966395a195619598536453925385915491))).map Grid.toRows)
private def box18909_6_gram106_run0 : Option (Grid 12) := box18909_6_gram106_run0Rows.map Grid.ofRows
private theorem box18909_6_gram106_run0_eq : (box18909_6_gram105_left.bind (run row18909Orientation.signs 31 0xa680a86086baa6b8a8b6a6958695986586538543a05260526532a891a6918591a291a971a9514351a031603154966395a195619598536453925385915491)) = box18909_6_gram106_run0 := by decide +kernel

private theorem box18909_6_gram106_run : box18909_6_gram105_left.bind (run row18909Orientation.signs 31 0xa680a86086baa6b8a8b6a6958695986586538543a05260526532a891a6918591a291a971a9514351a031603154966395a195619598536453925385915491) = box18909_6_gram106_run0 :=
  box18909_6_gram106_run0_eq

def box18909_6_gram106 : Tree 12 := .close 31 0xa680a86086baa6b8a8b6a6958695986586538543a05260526532a891a6918591a291a971a9514351a031603154966395a195619598536453925385915491
private theorem box18909_6_gram106_checked : box18909_6_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram106_run (by decide +kernel)

private def box18909_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram105_right.bind (run row18909Orientation.signs 14 0xa04240a1a451a4314231a031a397429692a5a495a19521956453a951))).map Grid.toRows)
private def box18909_6_gram107_run0 : Option (Grid 12) := box18909_6_gram107_run0Rows.map Grid.ofRows
private theorem box18909_6_gram107_run0_eq : (box18909_6_gram105_right.bind (run row18909Orientation.signs 14 0xa04240a1a451a4314231a031a397429692a5a495a19521956453a951)) = box18909_6_gram107_run0 := by decide +kernel

private theorem box18909_6_gram107_run : box18909_6_gram105_right.bind (run row18909Orientation.signs 14 0xa04240a1a451a4314231a031a397429692a5a495a19521956453a951) = box18909_6_gram107_run0 :=
  box18909_6_gram107_run0_eq

def box18909_6_gram107 : Tree 12 := .close 14 0xa04240a1a451a4314231a031a397429692a5a495a19521956453a951
private theorem box18909_6_gram107_checked : box18909_6_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram105_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram107_run (by decide +kernel)

def box18909_6_gram105 : Tree 12 := .split 63 0x98538591985365328591639598536532859163959853653285916395985365328591639598536532859121303210639598532153a052653285912130321063959853215365328591213032106395985321536532859143802130321063959853215381436532405185415431438021303210639521534051543121303210 5 9 (74651874370219) box18909_6_gram106 box18909_6_gram107
private theorem box18909_6_gram105_checked : box18909_6_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram105_run box18909_6_gram105_left_eq box18909_6_gram105_right_eq box18909_6_gram106_checked box18909_6_gram107_checked

def box18909_6_gram103 : Tree 12 := .split 84 0x503121303210a3975397756363727691a9716152653275a172a121303210215381436372213032105397a1957293726375a172a17691a291a971a9519251a19521536152653276a16390213032105397215361526052653275a16591a971a951905150316390213061203210539792a5a1952153605275a16591a291a971a951925190515031213061203210539772a5a19561942153605275a17591659154914391a971a2516120 3 9 (-136507749586644) box18909_6_gram104 box18909_6_gram105
private theorem box18909_6_gram103_checked : box18909_6_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram103_run box18909_6_gram103_left_eq box18909_6_gram103_right_eq box18909_6_gram104_checked box18909_6_gram105_checked

private def box18909_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram102_right.bind (run row18909Orientation.signs 29 0x5397215375a190515031213032105397a1957593215375a1a97132105397a1957593215375a1a97143515431a3975397a19575a154914391a971))).map Grid.toRows)
private def box18909_6_gram108_run0 : Option (Grid 12) := box18909_6_gram108_run0Rows.map Grid.ofRows
private theorem box18909_6_gram108_run0_eq : (box18909_6_gram102_right.bind (run row18909Orientation.signs 29 0x5397215375a190515031213032105397a1957593215375a1a97132105397a1957593215375a1a97143515431a3975397a19575a154914391a971)) = box18909_6_gram108_run0 := by decide +kernel

private theorem box18909_6_gram108_run : box18909_6_gram102_right.bind (run row18909Orientation.signs 29 0x5397215375a190515031213032105397a1957593215375a1a97132105397a1957593215375a1a97143515431a3975397a19575a154914391a971) = box18909_6_gram108_run0 :=
  box18909_6_gram108_run0_eq

private def box18909_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram108_run0 0 0 3 9 (-136507749586644) false).map Grid.toRows)
private def box18909_6_gram108_left : Option (Grid 12) := box18909_6_gram108_leftRows.map Grid.ofRows
private theorem box18909_6_gram108_left_eq : splitChild? row18909Orientation.signs box18909_6_gram108_run0 0 0 3 9 (-136507749586644) false = box18909_6_gram108_left := by decide +kernel

private def box18909_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram108_run0 0 0 3 9 (-136507749586644) true).map Grid.toRows)
private def box18909_6_gram108_right : Option (Grid 12) := box18909_6_gram108_rightRows.map Grid.ofRows
private theorem box18909_6_gram108_right_eq : splitChild? row18909Orientation.signs box18909_6_gram108_run0 0 0 3 9 (-136507749586644) true = box18909_6_gram108_right := by decide +kernel

private def box18909_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram108_left.bind (run row18909Orientation.signs 24 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391a97193519531639061203210))).map Grid.toRows)
private def box18909_6_gram109_run0 : Option (Grid 12) := box18909_6_gram109_run0Rows.map Grid.ofRows
private theorem box18909_6_gram109_run0_eq : (box18909_6_gram108_left.bind (run row18909Orientation.signs 24 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391a97193519531639061203210)) = box18909_6_gram109_run0 := by decide +kernel

private theorem box18909_6_gram109_run : box18909_6_gram108_left.bind (run row18909Orientation.signs 24 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391a97193519531639061203210) = box18909_6_gram109_run0 :=
  box18909_6_gram109_run0_eq

def box18909_6_gram109 : Tree 12 := .close 24 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391a97193519531639061203210
private theorem box18909_6_gram109_checked : box18909_6_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram109_run (by decide +kernel)

private def box18909_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram108_right.bind (run row18909Orientation.signs 31 0x3120219692a5619591656194a9736453a35265326391a291a971926121303210539721966395a1956195619475936453925361526532a971639021303210))).map Grid.toRows)
private def box18909_6_gram110_run0 : Option (Grid 12) := box18909_6_gram110_run0Rows.map Grid.ofRows
private theorem box18909_6_gram110_run0_eq : (box18909_6_gram108_right.bind (run row18909Orientation.signs 31 0x3120219692a5619591656194a9736453a35265326391a291a971926121303210539721966395a1956195619475936453925361526532a971639021303210)) = box18909_6_gram110_run0 := by decide +kernel

private theorem box18909_6_gram110_run : box18909_6_gram108_right.bind (run row18909Orientation.signs 31 0x3120219692a5619591656194a9736453a35265326391a291a971926121303210539721966395a1956195619475936453925361526532a971639021303210) = box18909_6_gram110_run0 :=
  box18909_6_gram110_run0_eq

def box18909_6_gram110 : Tree 12 := .close 31 0x3120219692a5619591656194a9736453a35265326391a291a971926121303210539721966395a1956195619475936453925361526532a971639021303210
private theorem box18909_6_gram110_checked : box18909_6_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram110_run (by decide +kernel)

def box18909_6_gram108 : Tree 12 := .split 29 0x5397215375a190515031213032105397a1957593215375a1a97132105397a1957593215375a1a97143515431a3975397a19575a154914391a971 3 9 (-136507749586644) box18909_6_gram109 box18909_6_gram110
private theorem box18909_6_gram108_checked : box18909_6_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram108_run box18909_6_gram108_left_eq box18909_6_gram108_right_eq box18909_6_gram109_checked box18909_6_gram110_checked

def box18909_6_gram102 : Tree 12 := .split 22 0xa1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195a971a195 1 9 (49449947831845) box18909_6_gram103 box18909_6_gram108
private theorem box18909_6_gram102_checked : box18909_6_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram102_run box18909_6_gram102_left_eq box18909_6_gram102_right_eq box18909_6_gram103_checked box18909_6_gram108_checked

private def box18909_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram101_right.bind (run row18909Orientation.signs 32 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a951213032102153213032105397a1957593215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_6_gram111_run0 : Option (Grid 12) := box18909_6_gram111_run0Rows.map Grid.ofRows
private theorem box18909_6_gram111_run0_eq : (box18909_6_gram101_right.bind (run row18909Orientation.signs 32 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a951213032102153213032105397a1957593215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a951a195a971a951a195)) = box18909_6_gram111_run0 := by decide +kernel

private def box18909_6_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram111_run0.bind (run row18909Orientation.signs 20 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a9512130321021532130))).map Grid.toRows)
private def box18909_6_gram111_run32 : Option (Grid 12) := box18909_6_gram111_run32Rows.map Grid.ofRows
private theorem box18909_6_gram111_run32_eq : (box18909_6_gram111_run0.bind (run row18909Orientation.signs 20 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a9512130321021532130)) = box18909_6_gram111_run32 := by decide +kernel

private theorem box18909_6_gram111_run : box18909_6_gram101_right.bind (run row18909Orientation.signs 52 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a951213032102153213032105397a1957593215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a951a195a971a951a195) = box18909_6_gram111_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a951213032102153213032105397a1957593215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a951a195a971a951a195 box18909_6_gram111_run0_eq (box18909_6_gram111_run32_eq)

private def box18909_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram111_run32 0 0 1 9 (49449947831845) false).map Grid.toRows)
private def box18909_6_gram111_left : Option (Grid 12) := box18909_6_gram111_leftRows.map Grid.ofRows
private theorem box18909_6_gram111_left_eq : splitChild? row18909Orientation.signs box18909_6_gram111_run32 0 0 1 9 (49449947831845) false = box18909_6_gram111_left := by decide +kernel

private def box18909_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram111_run32 0 0 1 9 (49449947831845) true).map Grid.toRows)
private def box18909_6_gram111_right : Option (Grid 12) := box18909_6_gram111_rightRows.map Grid.ofRows
private theorem box18909_6_gram111_right_eq : splitChild? row18909Orientation.signs box18909_6_gram111_run32 0 0 1 9 (49449947831845) true = box18909_6_gram111_right := by decide +kernel

private def box18909_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram111_left.bind (run row18909Orientation.signs 11 0xa93193a7a397a195a352a291a971a951925121303210))).map Grid.toRows)
private def box18909_6_gram112_run0 : Option (Grid 12) := box18909_6_gram112_run0Rows.map Grid.ofRows
private theorem box18909_6_gram112_run0_eq : (box18909_6_gram111_left.bind (run row18909Orientation.signs 11 0xa93193a7a397a195a352a291a971a951925121303210)) = box18909_6_gram112_run0 := by decide +kernel

private theorem box18909_6_gram112_run : box18909_6_gram111_left.bind (run row18909Orientation.signs 11 0xa93193a7a397a195a352a291a971a951925121303210) = box18909_6_gram112_run0 :=
  box18909_6_gram112_run0_eq

def box18909_6_gram112 : Tree 12 := .close 11 0xa93193a7a397a195a352a291a971a951925121303210
private theorem box18909_6_gram112_checked : box18909_6_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram112_run (by decide +kernel)

private def box18909_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram111_right.bind (run row18909Orientation.signs 17 0x312032a5a210a397a195a052a971a951a231a031a195a093a352a052a29190515031))).map Grid.toRows)
private def box18909_6_gram113_run0 : Option (Grid 12) := box18909_6_gram113_run0Rows.map Grid.ofRows
private theorem box18909_6_gram113_run0_eq : (box18909_6_gram111_right.bind (run row18909Orientation.signs 17 0x312032a5a210a397a195a052a971a951a231a031a195a093a352a052a29190515031)) = box18909_6_gram113_run0 := by decide +kernel

private theorem box18909_6_gram113_run : box18909_6_gram111_right.bind (run row18909Orientation.signs 17 0x312032a5a210a397a195a052a971a951a231a031a195a093a352a052a29190515031) = box18909_6_gram113_run0 :=
  box18909_6_gram113_run0_eq

def box18909_6_gram113 : Tree 12 := .close 17 0x312032a5a210a397a195a052a971a951a231a031a195a093a352a052a29190515031
private theorem box18909_6_gram113_checked : box18909_6_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram111_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram113_run (by decide +kernel)

def box18909_6_gram111 : Tree 12 := .split 52 0xa3975397a1959253215375a1a971a951213032105397a195215375a1a971a951213032102153213032105397a1957593215375a1a971a951213032105397a1957593215375a1a971a9515397a19575a1a971a951a195a971a951a195a971a951a195a971a951a195 1 9 (49449947831845) box18909_6_gram112 box18909_6_gram113
private theorem box18909_6_gram111_checked : box18909_6_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram111_run box18909_6_gram111_left_eq box18909_6_gram111_right_eq box18909_6_gram112_checked box18909_6_gram113_checked

def box18909_6_gram101 : Tree 12 := .split 0 0x0 5 9 (91923936083676) box18909_6_gram102 box18909_6_gram111
private theorem box18909_6_gram101_checked : box18909_6_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram99_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram101_run box18909_6_gram101_left_eq box18909_6_gram101_right_eq box18909_6_gram102_checked box18909_6_gram111_checked

def box18909_6_gram99 : Tree 12 := .split 0 0x0 3 9 (-159796477886777) box18909_6_gram100 box18909_6_gram101
private theorem box18909_6_gram99_checked : box18909_6_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram98_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram99_run box18909_6_gram99_left_eq box18909_6_gram99_right_eq box18909_6_gram100_checked box18909_6_gram101_checked

private def box18909_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram98_right.bind (run row18909Orientation.signs 22 0x312032a5a2313210a195a9757593215375a15391935153419130a195549143919031a3979153a97193519531))).map Grid.toRows)
private def box18909_6_gram114_run0 : Option (Grid 12) := box18909_6_gram114_run0Rows.map Grid.ofRows
private theorem box18909_6_gram114_run0_eq : (box18909_6_gram98_right.bind (run row18909Orientation.signs 22 0x312032a5a2313210a195a9757593215375a15391935153419130a195549143919031a3979153a97193519531)) = box18909_6_gram114_run0 := by decide +kernel

private theorem box18909_6_gram114_run : box18909_6_gram98_right.bind (run row18909Orientation.signs 22 0x312032a5a2313210a195a9757593215375a15391935153419130a195549143919031a3979153a97193519531) = box18909_6_gram114_run0 :=
  box18909_6_gram114_run0_eq

def box18909_6_gram114 : Tree 12 := .close 22 0x312032a5a2313210a195a9757593215375a15391935153419130a195549143919031a3979153a97193519531
private theorem box18909_6_gram114_checked : box18909_6_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram98_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram114_run (by decide +kernel)

def box18909_6_gram98 : Tree 12 := .split 0 0x0 1 9 (78835787577713) box18909_6_gram99 box18909_6_gram114
private theorem box18909_6_gram98_checked : box18909_6_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram97_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram98_run box18909_6_gram98_left_eq box18909_6_gram98_right_eq box18909_6_gram99_checked box18909_6_gram114_checked

private theorem box18909_6_gram115_run : box18909_6_gram97_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram97_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram97_right

private def box18909_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_right 0 0 1 9 (72977624723043) false).map Grid.toRows)
private def box18909_6_gram115_left : Option (Grid 12) := box18909_6_gram115_leftRows.map Grid.ofRows
private theorem box18909_6_gram115_left_eq : splitChild? row18909Orientation.signs box18909_6_gram97_right 0 0 1 9 (72977624723043) false = box18909_6_gram115_left := by decide +kernel

private def box18909_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram97_right 0 0 1 9 (72977624723043) true).map Grid.toRows)
private def box18909_6_gram115_right : Option (Grid 12) := box18909_6_gram115_rightRows.map Grid.ofRows
private theorem box18909_6_gram115_right_eq : splitChild? row18909Orientation.signs box18909_6_gram97_right 0 0 1 9 (72977624723043) true = box18909_6_gram115_right := by decide +kernel

private theorem box18909_6_gram116_run : box18909_6_gram115_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram115_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram115_left

private def box18909_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram115_left 0 0 3 9 (-159796477886777) false).map Grid.toRows)
private def box18909_6_gram116_left : Option (Grid 12) := box18909_6_gram116_leftRows.map Grid.ofRows
private theorem box18909_6_gram116_left_eq : splitChild? row18909Orientation.signs box18909_6_gram115_left 0 0 3 9 (-159796477886777) false = box18909_6_gram116_left := by decide +kernel

private def box18909_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram115_left 0 0 3 9 (-159796477886777) true).map Grid.toRows)
private def box18909_6_gram116_right : Option (Grid 12) := box18909_6_gram116_rightRows.map Grid.ofRows
private theorem box18909_6_gram116_right_eq : splitChild? row18909Orientation.signs box18909_6_gram115_left 0 0 3 9 (-159796477886777) true = box18909_6_gram116_right := by decide +kernel

private def box18909_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram116_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_6_gram117_run0 : Option (Grid 12) := box18909_6_gram117_run0Rows.map Grid.ofRows
private theorem box18909_6_gram117_run0_eq : (box18909_6_gram116_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_6_gram117_run0 := by decide +kernel

private theorem box18909_6_gram117_run : box18909_6_gram116_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_6_gram117_run0 :=
  box18909_6_gram117_run0_eq

def box18909_6_gram117 : Tree 12 := .close 1 0x9043
private theorem box18909_6_gram117_checked : box18909_6_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram116_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram117_run (by decide +kernel)

private def box18909_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram116_right.bind (run row18909Orientation.signs 2 0xa951a175))).map Grid.toRows)
private def box18909_6_gram118_run0 : Option (Grid 12) := box18909_6_gram118_run0Rows.map Grid.ofRows
private theorem box18909_6_gram118_run0_eq : (box18909_6_gram116_right.bind (run row18909Orientation.signs 2 0xa951a175)) = box18909_6_gram118_run0 := by decide +kernel

private theorem box18909_6_gram118_run : box18909_6_gram116_right.bind (run row18909Orientation.signs 2 0xa951a175) = box18909_6_gram118_run0 :=
  box18909_6_gram118_run0_eq

private def box18909_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram118_run0 0 0 5 9 (158273643198314) false).map Grid.toRows)
private def box18909_6_gram118_left : Option (Grid 12) := box18909_6_gram118_leftRows.map Grid.ofRows
private theorem box18909_6_gram118_left_eq : splitChild? row18909Orientation.signs box18909_6_gram118_run0 0 0 5 9 (158273643198314) false = box18909_6_gram118_left := by decide +kernel

private def box18909_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram118_run0 0 0 5 9 (158273643198314) true).map Grid.toRows)
private def box18909_6_gram118_right : Option (Grid 12) := box18909_6_gram118_rightRows.map Grid.ofRows
private theorem box18909_6_gram118_right_eq : splitChild? row18909Orientation.signs box18909_6_gram118_run0 0 0 5 9 (158273643198314) true = box18909_6_gram118_right := by decide +kernel

private def box18909_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram118_left.bind (run row18909Orientation.signs 9 0xa253a352a231a397a195a971a951a1952195))).map Grid.toRows)
private def box18909_6_gram119_run0 : Option (Grid 12) := box18909_6_gram119_run0Rows.map Grid.ofRows
private theorem box18909_6_gram119_run0_eq : (box18909_6_gram118_left.bind (run row18909Orientation.signs 9 0xa253a352a231a397a195a971a951a1952195)) = box18909_6_gram119_run0 := by decide +kernel

private theorem box18909_6_gram119_run : box18909_6_gram118_left.bind (run row18909Orientation.signs 9 0xa253a352a231a397a195a971a951a1952195) = box18909_6_gram119_run0 :=
  box18909_6_gram119_run0_eq

def box18909_6_gram119 : Tree 12 := .close 9 0xa253a352a231a397a195a971a951a1952195
private theorem box18909_6_gram119_checked : box18909_6_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram118_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram119_run (by decide +kernel)

private def box18909_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram118_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_6_gram120_run0 : Option (Grid 12) := box18909_6_gram120_run0Rows.map Grid.ofRows
private theorem box18909_6_gram120_run0_eq : (box18909_6_gram118_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_6_gram120_run0 := by decide +kernel

private theorem box18909_6_gram120_run : box18909_6_gram118_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_6_gram120_run0 :=
  box18909_6_gram120_run0_eq

def box18909_6_gram120 : Tree 12 := .close 2 0x31202195
private theorem box18909_6_gram120_checked : box18909_6_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram118_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram120_run (by decide +kernel)

def box18909_6_gram118 : Tree 12 := .split 2 0xa951a175 5 9 (158273643198314) box18909_6_gram119 box18909_6_gram120
private theorem box18909_6_gram118_checked : box18909_6_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram116_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram118_run box18909_6_gram118_left_eq box18909_6_gram118_right_eq box18909_6_gram119_checked box18909_6_gram120_checked

def box18909_6_gram116 : Tree 12 := .split 0 0x0 3 9 (-159796477886777) box18909_6_gram117 box18909_6_gram118
private theorem box18909_6_gram116_checked : box18909_6_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram116_run box18909_6_gram116_left_eq box18909_6_gram116_right_eq box18909_6_gram117_checked box18909_6_gram118_checked

private def box18909_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram115_right.bind (run row18909Orientation.signs 3 0x9132a397a971))).map Grid.toRows)
private def box18909_6_gram121_run0 : Option (Grid 12) := box18909_6_gram121_run0Rows.map Grid.ofRows
private theorem box18909_6_gram121_run0_eq : (box18909_6_gram115_right.bind (run row18909Orientation.signs 3 0x9132a397a971)) = box18909_6_gram121_run0 := by decide +kernel

private theorem box18909_6_gram121_run : box18909_6_gram115_right.bind (run row18909Orientation.signs 3 0x9132a397a971) = box18909_6_gram121_run0 :=
  box18909_6_gram121_run0_eq

private def box18909_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram121_run0 0 0 3 9 (-150738925465904) false).map Grid.toRows)
private def box18909_6_gram121_left : Option (Grid 12) := box18909_6_gram121_leftRows.map Grid.ofRows
private theorem box18909_6_gram121_left_eq : splitChild? row18909Orientation.signs box18909_6_gram121_run0 0 0 3 9 (-150738925465904) false = box18909_6_gram121_left := by decide +kernel

private def box18909_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram121_run0 0 0 3 9 (-150738925465904) true).map Grid.toRows)
private def box18909_6_gram121_right : Option (Grid 12) := box18909_6_gram121_rightRows.map Grid.ofRows
private theorem box18909_6_gram121_right_eq : splitChild? row18909Orientation.signs box18909_6_gram121_run0 0 0 3 9 (-150738925465904) true = box18909_6_gram121_right := by decide +kernel

private def box18909_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram121_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_6_gram122_run0 : Option (Grid 12) := box18909_6_gram122_run0Rows.map Grid.ofRows
private theorem box18909_6_gram122_run0_eq : (box18909_6_gram121_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_6_gram122_run0 := by decide +kernel

private theorem box18909_6_gram122_run : box18909_6_gram121_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_6_gram122_run0 :=
  box18909_6_gram122_run0_eq

def box18909_6_gram122 : Tree 12 := .close 1 0x9031
private theorem box18909_6_gram122_checked : box18909_6_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram121_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram122_run (by decide +kernel)

private def box18909_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram121_right.bind (run row18909Orientation.signs 4 0x9130a19595329031))).map Grid.toRows)
private def box18909_6_gram123_run0 : Option (Grid 12) := box18909_6_gram123_run0Rows.map Grid.ofRows
private theorem box18909_6_gram123_run0_eq : (box18909_6_gram121_right.bind (run row18909Orientation.signs 4 0x9130a19595329031)) = box18909_6_gram123_run0 := by decide +kernel

private theorem box18909_6_gram123_run : box18909_6_gram121_right.bind (run row18909Orientation.signs 4 0x9130a19595329031) = box18909_6_gram123_run0 :=
  box18909_6_gram123_run0_eq

private def box18909_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram123_run0 0 0 5 9 (157741100868721) false).map Grid.toRows)
private def box18909_6_gram123_left : Option (Grid 12) := box18909_6_gram123_leftRows.map Grid.ofRows
private theorem box18909_6_gram123_left_eq : splitChild? row18909Orientation.signs box18909_6_gram123_run0 0 0 5 9 (157741100868721) false = box18909_6_gram123_left := by decide +kernel

private def box18909_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram123_run0 0 0 5 9 (157741100868721) true).map Grid.toRows)
private def box18909_6_gram123_right : Option (Grid 12) := box18909_6_gram123_rightRows.map Grid.ofRows
private theorem box18909_6_gram123_right_eq : splitChild? row18909Orientation.signs box18909_6_gram123_run0 0 0 5 9 (157741100868721) true = box18909_6_gram123_right := by decide +kernel

private def box18909_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram123_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_6_gram124_run0 : Option (Grid 12) := box18909_6_gram124_run0Rows.map Grid.ofRows
private theorem box18909_6_gram124_run0_eq : (box18909_6_gram123_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_6_gram124_run0 := by decide +kernel

private theorem box18909_6_gram124_run : box18909_6_gram123_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_6_gram124_run0 :=
  box18909_6_gram124_run0_eq

private def box18909_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram124_run0 0 0 1 9 (97784691033704) false).map Grid.toRows)
private def box18909_6_gram124_left : Option (Grid 12) := box18909_6_gram124_leftRows.map Grid.ofRows
private theorem box18909_6_gram124_left_eq : splitChild? row18909Orientation.signs box18909_6_gram124_run0 0 0 1 9 (97784691033704) false = box18909_6_gram124_left := by decide +kernel

private def box18909_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram124_run0 0 0 1 9 (97784691033704) true).map Grid.toRows)
private def box18909_6_gram124_right : Option (Grid 12) := box18909_6_gram124_rightRows.map Grid.ofRows
private theorem box18909_6_gram124_right_eq : splitChild? row18909Orientation.signs box18909_6_gram124_run0 0 0 1 9 (97784691033704) true = box18909_6_gram124_right := by decide +kernel

private def box18909_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram124_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951))).map Grid.toRows)
private def box18909_6_gram125_run0 : Option (Grid 12) := box18909_6_gram125_run0Rows.map Grid.ofRows
private theorem box18909_6_gram125_run0_eq : (box18909_6_gram124_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951)) = box18909_6_gram125_run0 := by decide +kernel

private theorem box18909_6_gram125_run : box18909_6_gram124_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a031a397a097a1957093a971a951) = box18909_6_gram125_run0 :=
  box18909_6_gram125_run0_eq

def box18909_6_gram125 : Tree 12 := .close 11 0x10a3a352a052a231a031a397a097a1957093a971a951
private theorem box18909_6_gram125_checked : box18909_6_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram125_run (by decide +kernel)

private def box18909_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram124_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_6_gram126_run0 : Option (Grid 12) := box18909_6_gram126_run0Rows.map Grid.ofRows
private theorem box18909_6_gram126_run0_eq : (box18909_6_gram124_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_6_gram126_run0 := by decide +kernel

private theorem box18909_6_gram126_run : box18909_6_gram124_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_6_gram126_run0 :=
  box18909_6_gram126_run0_eq

def box18909_6_gram126 : Tree 12 := .close 1 0x9031
private theorem box18909_6_gram126_checked : box18909_6_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram126_run (by decide +kernel)

def box18909_6_gram124 : Tree 12 := .split 1 0xa195 1 9 (97784691033704) box18909_6_gram125 box18909_6_gram126
private theorem box18909_6_gram124_checked : box18909_6_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram123_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram124_run box18909_6_gram124_left_eq box18909_6_gram124_right_eq box18909_6_gram125_checked box18909_6_gram126_checked

private def box18909_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram123_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251))).map Grid.toRows)
private def box18909_6_gram127_run0 : Option (Grid 12) := box18909_6_gram127_run0Rows.map Grid.ofRows
private theorem box18909_6_gram127_run0_eq : (box18909_6_gram123_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251)) = box18909_6_gram127_run0 := by decide +kernel

private theorem box18909_6_gram127_run : box18909_6_gram123_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251) = box18909_6_gram127_run0 :=
  box18909_6_gram127_run0_eq

def box18909_6_gram127 : Tree 12 := .close 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251
private theorem box18909_6_gram127_checked : box18909_6_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram123_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram127_run (by decide +kernel)

def box18909_6_gram123 : Tree 12 := .split 4 0x9130a19595329031 5 9 (157741100868721) box18909_6_gram124 box18909_6_gram127
private theorem box18909_6_gram123_checked : box18909_6_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram123_run box18909_6_gram123_left_eq box18909_6_gram123_right_eq box18909_6_gram124_checked box18909_6_gram127_checked

def box18909_6_gram121 : Tree 12 := .split 3 0x9132a397a971 3 9 (-150738925465904) box18909_6_gram122 box18909_6_gram123
private theorem box18909_6_gram121_checked : box18909_6_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram115_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram121_run box18909_6_gram121_left_eq box18909_6_gram121_right_eq box18909_6_gram122_checked box18909_6_gram123_checked

def box18909_6_gram115 : Tree 12 := .split 0 0x0 1 9 (72977624723043) box18909_6_gram116 box18909_6_gram121
private theorem box18909_6_gram115_checked : box18909_6_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram115_run box18909_6_gram115_left_eq box18909_6_gram115_right_eq box18909_6_gram116_checked box18909_6_gram121_checked

def box18909_6_gram97 : Tree 12 := .split 2 0x63979083 5 9 (126468059510591) box18909_6_gram98 box18909_6_gram115
theorem box18909_6_gram97_checked : box18909_6_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram97_run box18909_6_gram97_left_eq box18909_6_gram97_right_eq box18909_6_gram98_checked box18909_6_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
