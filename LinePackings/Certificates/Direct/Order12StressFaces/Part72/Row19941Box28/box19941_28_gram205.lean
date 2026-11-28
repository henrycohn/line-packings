module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram204_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
private def box19941_28_gram205_run0 : Option (Grid 12) := box19941_28_gram205_run0Rows.map Grid.ofRows
private theorem box19941_28_gram205_run0_eq : (box19941_28_gram204_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_28_gram205_run0 := by decide +kernel

private theorem box19941_28_gram205_run : box19941_28_gram204_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_28_gram205_run0 :=
  box19941_28_gram205_run0_eq

private def box19941_28_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram205_run0 0 0 1 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram205_left : Option (Grid 12) := box19941_28_gram205_leftRows.map Grid.ofRows
private theorem box19941_28_gram205_left_eq : splitChild? row19941Orientation.signs box19941_28_gram205_run0 0 0 1 11 (51324154950001) false = box19941_28_gram205_left := by decide +kernel

private def box19941_28_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram205_run0 0 0 1 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram205_right : Option (Grid 12) := box19941_28_gram205_rightRows.map Grid.ofRows
private theorem box19941_28_gram205_right_eq : splitChild? row19941Orientation.signs box19941_28_gram205_run0 0 0 1 11 (51324154950001) true = box19941_28_gram205_right := by decide +kernel

private def box19941_28_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram205_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram206_run0 : Option (Grid 12) := box19941_28_gram206_run0Rows.map Grid.ofRows
private theorem box19941_28_gram206_run0_eq : (box19941_28_gram205_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram206_run0 := by decide +kernel

private theorem box19941_28_gram206_run : box19941_28_gram205_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram206_run0 :=
  box19941_28_gram206_run0_eq

private def box19941_28_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram206_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram206_left : Option (Grid 12) := box19941_28_gram206_leftRows.map Grid.ofRows
private theorem box19941_28_gram206_left_eq : splitChild? row19941Orientation.signs box19941_28_gram206_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram206_left := by decide +kernel

private def box19941_28_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram206_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram206_right : Option (Grid 12) := box19941_28_gram206_rightRows.map Grid.ofRows
private theorem box19941_28_gram206_right_eq : splitChild? row19941Orientation.signs box19941_28_gram206_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram206_right := by decide +kernel

private theorem box19941_28_gram207_run : box19941_28_gram206_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram206_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram206_left

private def box19941_28_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram206_left 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram207_left : Option (Grid 12) := box19941_28_gram207_leftRows.map Grid.ofRows
private theorem box19941_28_gram207_left_eq : splitChild? row19941Orientation.signs box19941_28_gram206_left 0 0 4 11 (51324154950001) false = box19941_28_gram207_left := by decide +kernel

private def box19941_28_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram206_left 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram207_right : Option (Grid 12) := box19941_28_gram207_rightRows.map Grid.ofRows
private theorem box19941_28_gram207_right_eq : splitChild? row19941Orientation.signs box19941_28_gram206_left 0 0 4 11 (51324154950001) true = box19941_28_gram207_right := by decide +kernel

private def box19941_28_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram207_left.bind (run row19941Orientation.signs 2 0x543143b1))).map Grid.toRows)
private def box19941_28_gram208_run0 : Option (Grid 12) := box19941_28_gram208_run0Rows.map Grid.ofRows
private theorem box19941_28_gram208_run0_eq : (box19941_28_gram207_left.bind (run row19941Orientation.signs 2 0x543143b1)) = box19941_28_gram208_run0 := by decide +kernel

private theorem box19941_28_gram208_run : box19941_28_gram207_left.bind (run row19941Orientation.signs 2 0x543143b1) = box19941_28_gram208_run0 :=
  box19941_28_gram208_run0_eq

private def box19941_28_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram208_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram208_left : Option (Grid 12) := box19941_28_gram208_leftRows.map Grid.ofRows
private theorem box19941_28_gram208_left_eq : splitChild? row19941Orientation.signs box19941_28_gram208_run0 0 0 1 11 (40051258604355) false = box19941_28_gram208_left := by decide +kernel

private def box19941_28_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram208_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram208_right : Option (Grid 12) := box19941_28_gram208_rightRows.map Grid.ofRows
private theorem box19941_28_gram208_right_eq : splitChild? row19941Orientation.signs box19941_28_gram208_run0 0 0 1 11 (40051258604355) true = box19941_28_gram208_right := by decide +kernel

private def box19941_28_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram208_left.bind (run row19941Orientation.signs 18 0x2153b052b210321021b02153b052b7a165715341b210a1b5a1b4814354b143b1b251b031))).map Grid.toRows)
private def box19941_28_gram209_run0 : Option (Grid 12) := box19941_28_gram209_run0Rows.map Grid.ofRows
private theorem box19941_28_gram209_run0_eq : (box19941_28_gram208_left.bind (run row19941Orientation.signs 18 0x2153b052b210321021b02153b052b7a165715341b210a1b5a1b4814354b143b1b251b031)) = box19941_28_gram209_run0 := by decide +kernel

private theorem box19941_28_gram209_run : box19941_28_gram208_left.bind (run row19941Orientation.signs 18 0x2153b052b210321021b02153b052b7a165715341b210a1b5a1b4814354b143b1b251b031) = box19941_28_gram209_run0 :=
  box19941_28_gram209_run0_eq

private def box19941_28_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram209_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram209_left : Option (Grid 12) := box19941_28_gram209_leftRows.map Grid.ofRows
private theorem box19941_28_gram209_left_eq : splitChild? row19941Orientation.signs box19941_28_gram209_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram209_left := by decide +kernel

private def box19941_28_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram209_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram209_right : Option (Grid 12) := box19941_28_gram209_rightRows.map Grid.ofRows
private theorem box19941_28_gram209_right_eq : splitChild? row19941Orientation.signs box19941_28_gram209_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram209_right := by decide +kernel

private def box19941_28_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram209_left.bind (run row19941Orientation.signs 32 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153b943b652b05260526532603263b1b671502161b021b0321093b8b2532153b9436052b67153418031502121b03210938484b381b3b652b052603243b121b0b210))).map Grid.toRows)
private def box19941_28_gram210_run0 : Option (Grid 12) := box19941_28_gram210_run0Rows.map Grid.ofRows
private theorem box19941_28_gram210_run0_eq : (box19941_28_gram209_left.bind (run row19941Orientation.signs 32 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153b943b652b05260526532603263b1b671502161b021b0321093b8b2532153b9436052b67153418031502121b03210938484b381b3b652b052603243b121b0b210)) = box19941_28_gram210_run0 := by decide +kernel

private def box19941_28_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram210_run0.bind (run row19941Orientation.signs 32 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153))).map Grid.toRows)
private def box19941_28_gram210_run32 : Option (Grid 12) := box19941_28_gram210_run32Rows.map Grid.ofRows
private theorem box19941_28_gram210_run32_eq : (box19941_28_gram210_run0.bind (run row19941Orientation.signs 32 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153)) = box19941_28_gram210_run32 := by decide +kernel

private def box19941_28_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram210_run32.bind (run row19941Orientation.signs 20 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943))).map Grid.toRows)
private def box19941_28_gram210_run64 : Option (Grid 12) := box19941_28_gram210_run64Rows.map Grid.ofRows
private theorem box19941_28_gram210_run64_eq : (box19941_28_gram210_run32.bind (run row19941Orientation.signs 20 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943)) = box19941_28_gram210_run64 := by decide +kernel

private theorem box19941_28_gram210_run : box19941_28_gram209_left.bind (run row19941Orientation.signs 84 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153b943b652b05260526532603263b1b671502161b021b0321093b8b2532153b9436052b67153418031502121b03210938484b381b3b652b052603243b121b0b210) = box19941_28_gram210_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153b943b652b05260526532603263b1b671502161b021b0321093b8b2532153b9436052b67153418031502121b03210938484b381b3b652b052603243b121b0b210 box19941_28_gram210_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153 box19941_28_gram210_run32_eq (box19941_28_gram210_run64_eq))

def box19941_28_gram210 : Tree 12 := .close 84 0x5062504154314031439093b8609490439062605240b1502164b021b0b94093b86094b2532153b943924390439062b0526052603242b140b1502164b021b0321093b89083b2532153b9439243b0526052603242b140b1b671502161b021b0321093b8b25342532153b943b652b05260526532603263b1b671502161b021b0321093b8b2532153b9436052b67153418031502121b03210938484b381b3b652b052603243b121b0b210
private theorem box19941_28_gram210_checked : box19941_28_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram210_run (by decide +kernel)

private def box19941_28_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram209_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b06320b031))).map Grid.toRows)
private def box19941_28_gram211_run0 : Option (Grid 12) := box19941_28_gram211_run0Rows.map Grid.ofRows
private theorem box19941_28_gram211_run0_eq : (box19941_28_gram209_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b06320b031)) = box19941_28_gram211_run0 := by decide +kernel

private theorem box19941_28_gram211_run : box19941_28_gram209_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323251532121b06320b031) = box19941_28_gram211_run0 :=
  box19941_28_gram211_run0_eq

def box19941_28_gram211 : Tree 12 := .close 9 0x52b3b253536265323251532121b06320b031
private theorem box19941_28_gram211_checked : box19941_28_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram211_run (by decide +kernel)

def box19941_28_gram209 : Tree 12 := .split 18 0x2153b052b210321021b02153b052b7a165715341b210a1b5a1b4814354b143b1b251b031 3 11 (-107688636678230) box19941_28_gram210 box19941_28_gram211
private theorem box19941_28_gram209_checked : box19941_28_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram208_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram209_run box19941_28_gram209_left_eq box19941_28_gram209_right_eq box19941_28_gram210_checked box19941_28_gram211_checked

private def box19941_28_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram208_right.bind (run row19941Orientation.signs 13 0x536232102153653253b15341652043b553b450b454b143b1b031))).map Grid.toRows)
private def box19941_28_gram212_run0 : Option (Grid 12) := box19941_28_gram212_run0Rows.map Grid.ofRows
private theorem box19941_28_gram212_run0_eq : (box19941_28_gram208_right.bind (run row19941Orientation.signs 13 0x536232102153653253b15341652043b553b450b454b143b1b031)) = box19941_28_gram212_run0 := by decide +kernel

private theorem box19941_28_gram212_run : box19941_28_gram208_right.bind (run row19941Orientation.signs 13 0x536232102153653253b15341652043b553b450b454b143b1b031) = box19941_28_gram212_run0 :=
  box19941_28_gram212_run0_eq

def box19941_28_gram212 : Tree 12 := .close 13 0x536232102153653253b15341652043b553b450b454b143b1b031
private theorem box19941_28_gram212_checked : box19941_28_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram208_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram212_run (by decide +kernel)

def box19941_28_gram208 : Tree 12 := .split 2 0x543143b1 1 11 (40051258604355) box19941_28_gram209 box19941_28_gram212
private theorem box19941_28_gram208_checked : box19941_28_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram207_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram208_run box19941_28_gram208_left_eq box19941_28_gram208_right_eq box19941_28_gram209_checked box19941_28_gram212_checked

private def box19941_28_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram207_right.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4))).map Grid.toRows)
private def box19941_28_gram213_run0 : Option (Grid 12) := box19941_28_gram213_run0Rows.map Grid.ofRows
private theorem box19941_28_gram213_run0_eq : (box19941_28_gram207_right.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4)) = box19941_28_gram213_run0 := by decide +kernel

private theorem box19941_28_gram213_run : box19941_28_gram207_right.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4) = box19941_28_gram213_run0 :=
  box19941_28_gram213_run0_eq

private def box19941_28_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram213_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
private def box19941_28_gram213_left : Option (Grid 12) := box19941_28_gram213_leftRows.map Grid.ofRows
private theorem box19941_28_gram213_left_eq : splitChild? row19941Orientation.signs box19941_28_gram213_run0 0 0 1 11 (40051258604355) false = box19941_28_gram213_left := by decide +kernel

private def box19941_28_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram213_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
private def box19941_28_gram213_right : Option (Grid 12) := box19941_28_gram213_rightRows.map Grid.ofRows
private theorem box19941_28_gram213_right_eq : splitChild? row19941Orientation.signs box19941_28_gram213_run0 0 0 1 11 (40051258604355) true = box19941_28_gram213_right := by decide +kernel

private def box19941_28_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram213_left.bind (run row19941Orientation.signs 5 0x6571814343b1b251b031))).map Grid.toRows)
private def box19941_28_gram214_run0 : Option (Grid 12) := box19941_28_gram214_run0Rows.map Grid.ofRows
private theorem box19941_28_gram214_run0_eq : (box19941_28_gram213_left.bind (run row19941Orientation.signs 5 0x6571814343b1b251b031)) = box19941_28_gram214_run0 := by decide +kernel

private theorem box19941_28_gram214_run : box19941_28_gram213_left.bind (run row19941Orientation.signs 5 0x6571814343b1b251b031) = box19941_28_gram214_run0 :=
  box19941_28_gram214_run0_eq

private def box19941_28_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram214_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram214_left : Option (Grid 12) := box19941_28_gram214_leftRows.map Grid.ofRows
private theorem box19941_28_gram214_left_eq : splitChild? row19941Orientation.signs box19941_28_gram214_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram214_left := by decide +kernel

private def box19941_28_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram214_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram214_right : Option (Grid 12) := box19941_28_gram214_rightRows.map Grid.ofRows
private theorem box19941_28_gram214_right_eq : splitChild? row19941Orientation.signs box19941_28_gram214_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram214_right := by decide +kernel

private def box19941_28_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram214_left.bind (run row19941Orientation.signs 12 0xb052b2103210215321b03210b052803121b0b21081b3b052))).map Grid.toRows)
private def box19941_28_gram215_run0 : Option (Grid 12) := box19941_28_gram215_run0Rows.map Grid.ofRows
private theorem box19941_28_gram215_run0_eq : (box19941_28_gram214_left.bind (run row19941Orientation.signs 12 0xb052b2103210215321b03210b052803121b0b21081b3b052)) = box19941_28_gram215_run0 := by decide +kernel

private theorem box19941_28_gram215_run : box19941_28_gram214_left.bind (run row19941Orientation.signs 12 0xb052b2103210215321b03210b052803121b0b21081b3b052) = box19941_28_gram215_run0 :=
  box19941_28_gram215_run0_eq

private def box19941_28_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram215_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram215_left : Option (Grid 12) := box19941_28_gram215_leftRows.map Grid.ofRows
private theorem box19941_28_gram215_left_eq : splitChild? row19941Orientation.signs box19941_28_gram215_run0 0 0 4 11 (62597051295646) false = box19941_28_gram215_left := by decide +kernel

private def box19941_28_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram215_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram215_right : Option (Grid 12) := box19941_28_gram215_rightRows.map Grid.ofRows
private theorem box19941_28_gram215_right_eq : splitChild? row19941Orientation.signs box19941_28_gram215_run0 0 0 4 11 (62597051295646) true = box19941_28_gram215_right := by decide +kernel

private def box19941_28_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram215_left.bind (run row19941Orientation.signs 32 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b49083b25342532153b9439243b05260526532603242b1b7a121b032406320b21093b850b442532153b943605253415431a1b450b4938484b354b143b142b140b1))).map Grid.toRows)
private def box19941_28_gram216_run0 : Option (Grid 12) := box19941_28_gram216_run0Rows.map Grid.ofRows
private theorem box19941_28_gram216_run0_eq : (box19941_28_gram215_left.bind (run row19941Orientation.signs 32 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b49083b25342532153b9439243b05260526532603242b1b7a121b032406320b21093b850b442532153b943605253415431a1b450b4938484b354b143b142b140b1)) = box19941_28_gram216_run0 := by decide +kernel

private def box19941_28_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram216_run0.bind (run row19941Orientation.signs 32 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b4))).map Grid.toRows)
private def box19941_28_gram216_run32 : Option (Grid 12) := box19941_28_gram216_run32Rows.map Grid.ofRows
private theorem box19941_28_gram216_run32_eq : (box19941_28_gram216_run0.bind (run row19941Orientation.signs 32 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b4)) = box19941_28_gram216_run32 := by decide +kernel

private def box19941_28_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram216_run32.bind (run row19941Orientation.signs 16 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253))).map Grid.toRows)
private def box19941_28_gram216_run64 : Option (Grid 12) := box19941_28_gram216_run64Rows.map Grid.ofRows
private theorem box19941_28_gram216_run64_eq : (box19941_28_gram216_run32.bind (run row19941Orientation.signs 16 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253)) = box19941_28_gram216_run64 := by decide +kernel

private theorem box19941_28_gram216_run : box19941_28_gram215_left.bind (run row19941Orientation.signs 80 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b49083b25342532153b9439243b05260526532603242b1b7a121b032406320b21093b850b442532153b943605253415431a1b450b4938484b354b143b142b140b1) = box19941_28_gram216_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b49083b25342532153b9439243b05260526532603242b1b7a121b032406320b21093b850b442532153b943605253415431a1b450b4938484b354b143b142b140b1 box19941_28_gram216_run0_eq (run_from_eq row19941Orientation.signs 32 16 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b4 box19941_28_gram216_run32_eq (box19941_28_gram216_run64_eq))

def box19941_28_gram216 : Tree 12 := .close 80 0xb26565b3b653b2535362635161b0b6906390b980b9409340324093b860944253b94390439062b652b052605240b1b67161b03240643093b850b46094b253b943924390439062b652b0526052603242b140b1b67121b032406430632093b850b49083b25342532153b9439243b05260526532603242b1b7a121b032406320b21093b850b442532153b943605253415431a1b450b4938484b354b143b142b140b1
private theorem box19941_28_gram216_checked : box19941_28_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram215_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram216_run (by decide +kernel)

private def box19941_28_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram215_right.bind (run row19941Orientation.signs 24 0xb052b21093b82153b941321021539143b05221b0b210321093b821536052b9415341543150b4938484b3914354b143b1))).map Grid.toRows)
private def box19941_28_gram217_run0 : Option (Grid 12) := box19941_28_gram217_run0Rows.map Grid.ofRows
private theorem box19941_28_gram217_run0_eq : (box19941_28_gram215_right.bind (run row19941Orientation.signs 24 0xb052b21093b82153b941321021539143b05221b0b210321093b821536052b9415341543150b4938484b3914354b143b1)) = box19941_28_gram217_run0 := by decide +kernel

private theorem box19941_28_gram217_run : box19941_28_gram215_right.bind (run row19941Orientation.signs 24 0xb052b21093b82153b941321021539143b05221b0b210321093b821536052b9415341543150b4938484b3914354b143b1) = box19941_28_gram217_run0 :=
  box19941_28_gram217_run0_eq

private def box19941_28_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram217_run0 0 0 4 11 (68233499468469) false).map Grid.toRows)
private def box19941_28_gram217_left : Option (Grid 12) := box19941_28_gram217_leftRows.map Grid.ofRows
private theorem box19941_28_gram217_left_eq : splitChild? row19941Orientation.signs box19941_28_gram217_run0 0 0 4 11 (68233499468469) false = box19941_28_gram217_left := by decide +kernel

private def box19941_28_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram217_run0 0 0 4 11 (68233499468469) true).map Grid.toRows)
private def box19941_28_gram217_right : Option (Grid 12) := box19941_28_gram217_rightRows.map Grid.ofRows
private theorem box19941_28_gram217_right_eq : splitChild? row19941Orientation.signs box19941_28_gram217_run0 0 0 4 11 (68233499468469) true = box19941_28_gram217_right := by decide +kernel

private def box19941_28_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram217_left.bind (run row19941Orientation.signs 32 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b0324064306320321093b89083b25342532153b94392439143536260526532b941534150415431324093b8918484b34253b943914354b143b142b140b121b063203210))).map Grid.toRows)
private def box19941_28_gram218_run0 : Option (Grid 12) := box19941_28_gram218_run0Rows.map Grid.ofRows
private theorem box19941_28_gram218_run0_eq : (box19941_28_gram217_left.bind (run row19941Orientation.signs 32 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b0324064306320321093b89083b25342532153b94392439143536260526532b941534150415431324093b8918484b34253b943914354b143b142b140b121b063203210)) = box19941_28_gram218_run0 := by decide +kernel

private def box19941_28_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram218_run0.bind (run row19941Orientation.signs 32 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b03240))).map Grid.toRows)
private def box19941_28_gram218_run32 : Option (Grid 12) := box19941_28_gram218_run32Rows.map Grid.ofRows
private theorem box19941_28_gram218_run32_eq : (box19941_28_gram218_run0.bind (run row19941Orientation.signs 32 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b03240)) = box19941_28_gram218_run32 := by decide +kernel

private def box19941_28_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram218_run32.bind (run row19941Orientation.signs 14 0x21535362536161b021b0b690b980b620321063946094b25361532153))).map Grid.toRows)
private def box19941_28_gram218_run64 : Option (Grid 12) := box19941_28_gram218_run64Rows.map Grid.ofRows
private theorem box19941_28_gram218_run64_eq : (box19941_28_gram218_run32.bind (run row19941Orientation.signs 14 0x21535362536161b021b0b690b980b620321063946094b25361532153)) = box19941_28_gram218_run64 := by decide +kernel

private theorem box19941_28_gram218_run : box19941_28_gram217_left.bind (run row19941Orientation.signs 78 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b0324064306320321093b89083b25342532153b94392439143536260526532b941534150415431324093b8918484b34253b943914354b143b142b140b121b063203210) = box19941_28_gram218_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b0324064306320321093b89083b25342532153b94392439143536260526532b941534150415431324093b8918484b34253b943914354b143b142b140b121b063203210 box19941_28_gram218_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b03240 box19941_28_gram218_run32_eq (box19941_28_gram218_run64_eq))

def box19941_28_gram218 : Tree 12 := .close 78 0x21535362536161b021b0b690b980b620321063946094b25361532153904353629062b652b0526052653240b1b671503121b0643063206120321093b86094b2532153b9439243904353629062b052605265326032b941503121b0324064306320321093b89083b25342532153b94392439143536260526532b941534150415431324093b8918484b34253b943914354b143b142b140b121b063203210
private theorem box19941_28_gram218_checked : box19941_28_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram217_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram218_run (by decide +kernel)

private def box19941_28_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram217_right.bind (run row19941Orientation.signs 32 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430632093b89083b2534253b943924391435362b0526052653232406320b21093b842532153b943b941534150413240a1b49384918484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_28_gram219_run0 : Option (Grid 12) := box19941_28_gram219_run0Rows.map Grid.ofRows
private theorem box19941_28_gram219_run0_eq : (box19941_28_gram217_right.bind (run row19941Orientation.signs 32 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430632093b89083b2534253b943924391435362b0526052653232406320b21093b842532153b943b941534150413240a1b49384918484b3425354b143b142b140b1)) = box19941_28_gram219_run0 := by decide +kernel

private def box19941_28_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram219_run0.bind (run row19941Orientation.signs 32 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430))).map Grid.toRows)
private def box19941_28_gram219_run32 : Option (Grid 12) := box19941_28_gram219_run32Rows.map Grid.ofRows
private theorem box19941_28_gram219_run32_eq : (box19941_28_gram219_run0.bind (run row19941Orientation.signs 32 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430)) = box19941_28_gram219_run32 := by decide +kernel

private def box19941_28_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram219_run32.bind (run row19941Orientation.signs 28 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b05260526532))).map Grid.toRows)
private def box19941_28_gram219_run64 : Option (Grid 12) := box19941_28_gram219_run64Rows.map Grid.ofRows
private theorem box19941_28_gram219_run64_eq : (box19941_28_gram219_run32.bind (run row19941Orientation.signs 28 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b05260526532)) = box19941_28_gram219_run64 := by decide +kernel

private theorem box19941_28_gram219_run : box19941_28_gram217_right.bind (run row19941Orientation.signs 92 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430632093b89083b2534253b943924391435362b0526052653232406320b21093b842532153b943b941534150413240a1b49384918484b3425354b143b142b140b1) = box19941_28_gram219_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430632093b89083b2534253b943924391435362b0526052653232406320b21093b842532153b943b941534150413240a1b49384918484b3425354b143b142b140b1 box19941_28_gram219_run0_eq (run_from_eq row19941Orientation.signs 32 28 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430 box19941_28_gram219_run32_eq (box19941_28_gram219_run64_eq))

def box19941_28_gram219 : Tree 12 := .close 92 0xb693b963b653536265325361635161b0b690b980b9409340b620321093b863946094b25361532153b943904353629062b652b0526052653240b1b671503161b021b0324064306320321093b8609471b3b25342532153b9439243904353629062b652b05260526532603240b1b7a1b671b941543132406430632093b89083b2534253b943924391435362b0526052653232406320b21093b842532153b943b941534150413240a1b49384918484b3425354b143b142b140b1
private theorem box19941_28_gram219_checked : box19941_28_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram219_run (by decide +kernel)

def box19941_28_gram217 : Tree 12 := .split 24 0xb052b21093b82153b941321021539143b05221b0b210321093b821536052b9415341543150b4938484b3914354b143b1 4 11 (68233499468469) box19941_28_gram218 box19941_28_gram219
private theorem box19941_28_gram217_checked : box19941_28_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram217_run box19941_28_gram217_left_eq box19941_28_gram217_right_eq box19941_28_gram218_checked box19941_28_gram219_checked

def box19941_28_gram215 : Tree 12 := .split 12 0xb052b2103210215321b03210b052803121b0b21081b3b052 4 11 (62597051295646) box19941_28_gram216 box19941_28_gram217
private theorem box19941_28_gram215_checked : box19941_28_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram215_run box19941_28_gram215_left_eq box19941_28_gram215_right_eq box19941_28_gram216_checked box19941_28_gram217_checked

private def box19941_28_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram214_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210))).map Grid.toRows)
private def box19941_28_gram220_run0 : Option (Grid 12) := box19941_28_gram220_run0Rows.map Grid.ofRows
private theorem box19941_28_gram220_run0_eq : (box19941_28_gram214_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210)) = box19941_28_gram220_run0 := by decide +kernel

private theorem box19941_28_gram220_run : box19941_28_gram214_right.bind (run row19941Orientation.signs 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210) = box19941_28_gram220_run0 :=
  box19941_28_gram220_run0_eq

def box19941_28_gram220 : Tree 12 := .close 13 0x52b3b25353626532325121b06320b253b052605250b1b031b210
private theorem box19941_28_gram220_checked : box19941_28_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram220_run (by decide +kernel)

def box19941_28_gram214 : Tree 12 := .split 5 0x6571814343b1b251b031 3 11 (-107688636678230) box19941_28_gram215 box19941_28_gram220
private theorem box19941_28_gram214_checked : box19941_28_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram214_run box19941_28_gram214_left_eq box19941_28_gram214_right_eq box19941_28_gram215_checked box19941_28_gram220_checked

private def box19941_28_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram213_right.bind (run row19941Orientation.signs 32 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b163515341543161b0324043b595a4938484b3b4534253b65260526532a5b143b150b1b67143515341b731543184b06520b310b21050b480b354b143b140b1b051b031))).map Grid.toRows)
private def box19941_28_gram221_run0 : Option (Grid 12) := box19941_28_gram221_run0Rows.map Grid.ofRows
private theorem box19941_28_gram221_run0_eq : (box19941_28_gram213_right.bind (run row19941Orientation.signs 32 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b163515341543161b0324043b595a4938484b3b4534253b65260526532a5b143b150b1b67143515341b731543184b06520b310b21050b480b354b143b140b1b051b031)) = box19941_28_gram221_run0 := by decide +kernel

private def box19941_28_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram221_run0.bind (run row19941Orientation.signs 20 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b16351))).map Grid.toRows)
private def box19941_28_gram221_run32 : Option (Grid 12) := box19941_28_gram221_run32Rows.map Grid.ofRows
private theorem box19941_28_gram221_run32_eq : (box19941_28_gram221_run0.bind (run row19941Orientation.signs 20 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b16351)) = box19941_28_gram221_run32 := by decide +kernel

private theorem box19941_28_gram221_run : box19941_28_gram213_right.bind (run row19941Orientation.signs 52 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b163515341543161b0324043b595a4938484b3b4534253b65260526532a5b143b150b1b67143515341b731543184b06520b310b21050b480b354b143b140b1b051b031) = box19941_28_gram221_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b163515341543161b0324043b595a4938484b3b4534253b65260526532a5b143b150b1b67143515341b731543184b06520b310b21050b480b354b143b140b1b051b031 box19941_28_gram221_run0_eq (box19941_28_gram221_run32_eq)

def box19941_28_gram221 : Tree 12 := .close 52 0x43606350653043b560949084905484b380b3b45364539543904360526532603254b153b140b163515341543161b0324043b595a4938484b3b4534253b65260526532a5b143b150b1b67143515341b731543184b06520b310b21050b480b354b143b140b1b051b031
private theorem box19941_28_gram221_checked : box19941_28_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram213_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram221_run (by decide +kernel)

def box19941_28_gram213 : Tree 12 := .split 3 0x43baa3b1a1b4 1 11 (40051258604355) box19941_28_gram214 box19941_28_gram221
private theorem box19941_28_gram213_checked : box19941_28_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram207_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram213_run box19941_28_gram213_left_eq box19941_28_gram213_right_eq box19941_28_gram214_checked box19941_28_gram221_checked

def box19941_28_gram207 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram208 box19941_28_gram213
private theorem box19941_28_gram207_checked : box19941_28_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram206_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram207_run box19941_28_gram207_left_eq box19941_28_gram207_right_eq box19941_28_gram208_checked box19941_28_gram213_checked

private def box19941_28_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram206_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_28_gram222_run0 : Option (Grid 12) := box19941_28_gram222_run0Rows.map Grid.ofRows
private theorem box19941_28_gram222_run0_eq : (box19941_28_gram206_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_28_gram222_run0 := by decide +kernel

private theorem box19941_28_gram222_run : box19941_28_gram206_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_28_gram222_run0 :=
  box19941_28_gram222_run0_eq

def box19941_28_gram222 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_28_gram222_checked : box19941_28_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram222_run (by decide +kernel)

def box19941_28_gram206 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram207 box19941_28_gram222
private theorem box19941_28_gram206_checked : box19941_28_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram206_run box19941_28_gram206_left_eq box19941_28_gram206_right_eq box19941_28_gram207_checked box19941_28_gram222_checked

private def box19941_28_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram205_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram223_run0 : Option (Grid 12) := box19941_28_gram223_run0Rows.map Grid.ofRows
private theorem box19941_28_gram223_run0_eq : (box19941_28_gram205_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram223_run0 := by decide +kernel

private theorem box19941_28_gram223_run : box19941_28_gram205_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram223_run0 :=
  box19941_28_gram223_run0_eq

private def box19941_28_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram223_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
private def box19941_28_gram223_left : Option (Grid 12) := box19941_28_gram223_leftRows.map Grid.ofRows
private theorem box19941_28_gram223_left_eq : splitChild? row19941Orientation.signs box19941_28_gram223_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram223_left := by decide +kernel

private def box19941_28_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram223_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
private def box19941_28_gram223_right : Option (Grid 12) := box19941_28_gram223_rightRows.map Grid.ofRows
private theorem box19941_28_gram223_right_eq : splitChild? row19941Orientation.signs box19941_28_gram223_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram223_right := by decide +kernel

private theorem box19941_28_gram224_run : box19941_28_gram223_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram223_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram223_left

private def box19941_28_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram223_left 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram224_left : Option (Grid 12) := box19941_28_gram224_leftRows.map Grid.ofRows
private theorem box19941_28_gram224_left_eq : splitChild? row19941Orientation.signs box19941_28_gram223_left 0 0 4 11 (51324154950001) false = box19941_28_gram224_left := by decide +kernel

private def box19941_28_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram223_left 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram224_right : Option (Grid 12) := box19941_28_gram224_rightRows.map Grid.ofRows
private theorem box19941_28_gram224_right_eq : splitChild? row19941Orientation.signs box19941_28_gram223_left 0 0 4 11 (51324154950001) true = box19941_28_gram224_right := by decide +kernel

private def box19941_28_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram224_left.bind (run row19941Orientation.signs 25 0x2130321021536152605265322130632032106052653221306520632032102153605250b15341b03150b4b04343b143ba54b1))).map Grid.toRows)
private def box19941_28_gram225_run0 : Option (Grid 12) := box19941_28_gram225_run0Rows.map Grid.ofRows
private theorem box19941_28_gram225_run0_eq : (box19941_28_gram224_left.bind (run row19941Orientation.signs 25 0x2130321021536152605265322130632032106052653221306520632032102153605250b15341b03150b4b04343b143ba54b1)) = box19941_28_gram225_run0 := by decide +kernel

private theorem box19941_28_gram225_run : box19941_28_gram224_left.bind (run row19941Orientation.signs 25 0x2130321021536152605265322130632032106052653221306520632032102153605250b15341b03150b4b04343b143ba54b1) = box19941_28_gram225_run0 :=
  box19941_28_gram225_run0_eq

private def box19941_28_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram225_run0 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram225_left : Option (Grid 12) := box19941_28_gram225_leftRows.map Grid.ofRows
private theorem box19941_28_gram225_left_eq : splitChild? row19941Orientation.signs box19941_28_gram225_run0 0 0 1 11 (62597051295646) false = box19941_28_gram225_left := by decide +kernel

private def box19941_28_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram225_run0 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram225_right : Option (Grid 12) := box19941_28_gram225_rightRows.map Grid.ofRows
private theorem box19941_28_gram225_right_eq : splitChild? row19941Orientation.signs box19941_28_gram225_run0 0 0 1 11 (62597051295646) true = box19941_28_gram225_right := by decide +kernel

private def box19941_28_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram225_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031))).map Grid.toRows)
private def box19941_28_gram226_run0 : Option (Grid 12) := box19941_28_gram226_run0Rows.map Grid.ofRows
private theorem box19941_28_gram226_run0_eq : (box19941_28_gram225_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031)) = box19941_28_gram226_run0 := by decide +kernel

private theorem box19941_28_gram226_run : box19941_28_gram225_left.bind (run row19941Orientation.signs 7 0xb15353b1b310531050b1b051b031) = box19941_28_gram226_run0 :=
  box19941_28_gram226_run0_eq

def box19941_28_gram226 : Tree 12 := .close 7 0xb15353b1b310531050b1b051b031
private theorem box19941_28_gram226_checked : box19941_28_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram226_run (by decide +kernel)

private def box19941_28_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram225_right.bind (run row19941Orientation.signs 32 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153b65260526532b67184b064b061b02150b7306320b3105310b210321080b32153b65260526532603254b170b150b140b1b671b251b051b731b031213063203210))).map Grid.toRows)
private def box19941_28_gram227_run0 : Option (Grid 12) := box19941_28_gram227_run0Rows.map Grid.ofRows
private theorem box19941_28_gram227_run0_eq : (box19941_28_gram225_right.bind (run row19941Orientation.signs 32 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153b65260526532b67184b064b061b02150b7306320b3105310b210321080b32153b65260526532603254b170b150b140b1b671b251b051b731b031213063203210)) = box19941_28_gram227_run0 := by decide +kernel

private def box19941_28_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram227_run0.bind (run row19941Orientation.signs 19 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153))).map Grid.toRows)
private def box19941_28_gram227_run32 : Option (Grid 12) := box19941_28_gram227_run32Rows.map Grid.ofRows
private theorem box19941_28_gram227_run32_eq : (box19941_28_gram227_run0.bind (run row19941Orientation.signs 19 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153)) = box19941_28_gram227_run32 := by decide +kernel

private theorem box19941_28_gram227_run : box19941_28_gram225_right.bind (run row19941Orientation.signs 51 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153b65260526532b67184b064b061b02150b7306320b3105310b210321080b32153b65260526532603254b170b150b140b1b671b251b051b731b031213063203210) = box19941_28_gram227_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153b65260526532b67184b064b061b02150b7306320b3105310b210321080b32153b65260526532603254b170b150b140b1b671b251b051b731b031213063203210 box19941_28_gram227_run0_eq (box19941_28_gram227_run32_eq)

def box19941_28_gram227 : Tree 12 := .close 51 0x65306510631061b460b4b654b65260526532635164b061b0b680b210321060b4869480b32153b65260526532b67184b064b061b02150b7306320b3105310b210321080b32153b65260526532603254b170b150b140b1b671b251b051b731b031213063203210
private theorem box19941_28_gram227_checked : box19941_28_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram227_run (by decide +kernel)

def box19941_28_gram225 : Tree 12 := .split 25 0x2130321021536152605265322130632032106052653221306520632032102153605250b15341b03150b4b04343b143ba54b1 1 11 (62597051295646) box19941_28_gram226 box19941_28_gram227
private theorem box19941_28_gram225_checked : box19941_28_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram225_run box19941_28_gram225_left_eq box19941_28_gram225_right_eq box19941_28_gram226_checked box19941_28_gram227_checked

private theorem box19941_28_gram228_run : box19941_28_gram224_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram224_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram224_right

private def box19941_28_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram224_right 0 0 1 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram228_left : Option (Grid 12) := box19941_28_gram228_leftRows.map Grid.ofRows
private theorem box19941_28_gram228_left_eq : splitChild? row19941Orientation.signs box19941_28_gram224_right 0 0 1 11 (62597051295646) false = box19941_28_gram228_left := by decide +kernel

private def box19941_28_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram224_right 0 0 1 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram228_right : Option (Grid 12) := box19941_28_gram228_rightRows.map Grid.ofRows
private theorem box19941_28_gram228_right_eq : splitChild? row19941Orientation.signs box19941_28_gram224_right 0 0 1 11 (62597051295646) true = box19941_28_gram228_right := by decide +kernel

private def box19941_28_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram228_left.bind (run row19941Orientation.signs 12 0xb15353b15341b310b04343b143baa3b14351a1b454b1b051))).map Grid.toRows)
private def box19941_28_gram229_run0 : Option (Grid 12) := box19941_28_gram229_run0Rows.map Grid.ofRows
private theorem box19941_28_gram229_run0_eq : (box19941_28_gram228_left.bind (run row19941Orientation.signs 12 0xb15353b15341b310b04343b143baa3b14351a1b454b1b051)) = box19941_28_gram229_run0 := by decide +kernel

private theorem box19941_28_gram229_run : box19941_28_gram228_left.bind (run row19941Orientation.signs 12 0xb15353b15341b310b04343b143baa3b14351a1b454b1b051) = box19941_28_gram229_run0 :=
  box19941_28_gram229_run0_eq

def box19941_28_gram229 : Tree 12 := .close 12 0xb15353b15341b310b04343b143baa3b14351a1b454b1b051
private theorem box19941_28_gram229_checked : box19941_28_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram229_run (by decide +kernel)

private def box19941_28_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram228_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram230_run0 : Option (Grid 12) := box19941_28_gram230_run0Rows.map Grid.ofRows
private theorem box19941_28_gram230_run0_eq : (box19941_28_gram228_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram230_run0 := by decide +kernel

private theorem box19941_28_gram230_run : box19941_28_gram228_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram230_run0 :=
  box19941_28_gram230_run0_eq

private def box19941_28_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram230_run0 0 0 3 11 (-107688636678230) false).map Grid.toRows)
private def box19941_28_gram230_left : Option (Grid 12) := box19941_28_gram230_leftRows.map Grid.ofRows
private theorem box19941_28_gram230_left_eq : splitChild? row19941Orientation.signs box19941_28_gram230_run0 0 0 3 11 (-107688636678230) false = box19941_28_gram230_left := by decide +kernel

private def box19941_28_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram230_run0 0 0 3 11 (-107688636678230) true).map Grid.toRows)
private def box19941_28_gram230_right : Option (Grid 12) := box19941_28_gram230_rightRows.map Grid.ofRows
private theorem box19941_28_gram230_right_eq : splitChild? row19941Orientation.signs box19941_28_gram230_run0 0 0 3 11 (-107688636678230) true = box19941_28_gram230_right := by decide +kernel

private def box19941_28_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram230_left.bind (run row19941Orientation.signs 17 0x51b3b1535362653263203210215353b12150531050b1b031b073708187b381b3b731))).map Grid.toRows)
private def box19941_28_gram231_run0 : Option (Grid 12) := box19941_28_gram231_run0Rows.map Grid.ofRows
private theorem box19941_28_gram231_run0_eq : (box19941_28_gram230_left.bind (run row19941Orientation.signs 17 0x51b3b1535362653263203210215353b12150531050b1b031b073708187b381b3b731)) = box19941_28_gram231_run0 := by decide +kernel

private theorem box19941_28_gram231_run : box19941_28_gram230_left.bind (run row19941Orientation.signs 17 0x51b3b1535362653263203210215353b12150531050b1b031b073708187b381b3b731) = box19941_28_gram231_run0 :=
  box19941_28_gram231_run0_eq

def box19941_28_gram231 : Tree 12 := .close 17 0x51b3b1535362653263203210215353b12150531050b1b031b073708187b381b3b731
private theorem box19941_28_gram231_checked : box19941_28_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram231_run (by decide +kernel)

private def box19941_28_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram230_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_28_gram232_run0 : Option (Grid 12) := box19941_28_gram232_run0Rows.map Grid.ofRows
private theorem box19941_28_gram232_run0_eq : (box19941_28_gram230_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_28_gram232_run0 := by decide +kernel

private theorem box19941_28_gram232_run : box19941_28_gram230_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_28_gram232_run0 :=
  box19941_28_gram232_run0_eq

def box19941_28_gram232 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_28_gram232_checked : box19941_28_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram232_run (by decide +kernel)

def box19941_28_gram230 : Tree 12 := .split 1 0xb051 3 11 (-107688636678230) box19941_28_gram231 box19941_28_gram232
private theorem box19941_28_gram230_checked : box19941_28_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram230_run box19941_28_gram230_left_eq box19941_28_gram230_right_eq box19941_28_gram231_checked box19941_28_gram232_checked

def box19941_28_gram228 : Tree 12 := .split 0 0x0 1 11 (62597051295646) box19941_28_gram229 box19941_28_gram230
private theorem box19941_28_gram228_checked : box19941_28_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram228_run box19941_28_gram228_left_eq box19941_28_gram228_right_eq box19941_28_gram229_checked box19941_28_gram230_checked

def box19941_28_gram224 : Tree 12 := .split 0 0x0 4 11 (51324154950001) box19941_28_gram225 box19941_28_gram228
private theorem box19941_28_gram224_checked : box19941_28_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram224_run box19941_28_gram224_left_eq box19941_28_gram224_right_eq box19941_28_gram225_checked box19941_28_gram228_checked

private def box19941_28_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_28_gram233_run0 : Option (Grid 12) := box19941_28_gram233_run0Rows.map Grid.ofRows
private theorem box19941_28_gram233_run0_eq : (box19941_28_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_28_gram233_run0 := by decide +kernel

private theorem box19941_28_gram233_run : box19941_28_gram223_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_28_gram233_run0 :=
  box19941_28_gram233_run0_eq

def box19941_28_gram233 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_28_gram233_checked : box19941_28_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram233_run (by decide +kernel)

def box19941_28_gram223 : Tree 12 := .split 1 0xb051 3 11 (-96415740332584) box19941_28_gram224 box19941_28_gram233
private theorem box19941_28_gram223_checked : box19941_28_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram205_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram223_run box19941_28_gram223_left_eq box19941_28_gram223_right_eq box19941_28_gram224_checked box19941_28_gram233_checked

def box19941_28_gram205 : Tree 12 := .split 1 0x4251 1 11 (51324154950001) box19941_28_gram206 box19941_28_gram223
theorem box19941_28_gram205_checked : box19941_28_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram205_run box19941_28_gram205_left_eq box19941_28_gram205_right_eq box19941_28_gram206_checked box19941_28_gram223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
