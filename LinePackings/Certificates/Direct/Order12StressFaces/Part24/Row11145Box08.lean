module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11145_8_start : Option (Grid 12) := box11145_8_startRows.map Grid.ofRows
private theorem box11145_8_start_eq : (some (angleStart row11145Pattern row11145Cuts (206743370393976, 207112806300908))) = box11145_8_start := by decide +kernel

private def box11145_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_start.bind (run row11145Orientation.signs 27 0x938797ba95ba95b7ba97b897a89797ba75a9ba97321097baa8b795b7ba97214097bab8a975a995b7b387b176ba757261924140212140))).map Grid.toRows)
private def box11145_8_gram0_run0 : Option (Grid 12) := box11145_8_gram0_run0Rows.map Grid.ofRows
private theorem box11145_8_gram0_run0_eq : (box11145_8_start.bind (run row11145Orientation.signs 27 0x938797ba95ba95b7ba97b897a89797ba75a9ba97321097baa8b795b7ba97214097bab8a975a995b7b387b176ba757261924140212140)) = box11145_8_gram0_run0 := by decide +kernel

private theorem box11145_8_gram0_run : box11145_8_start.bind (run row11145Orientation.signs 27 0x938797ba95ba95b7ba97b897a89797ba75a9ba97321097baa8b795b7ba97214097bab8a975a995b7b387b176ba757261924140212140) = box11145_8_gram0_run0 :=
  box11145_8_gram0_run0_eq

private def box11145_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram0_run0 0 0 4 7 (-121480594871319) false).map Grid.toRows)
private def box11145_8_gram0_left : Option (Grid 12) := box11145_8_gram0_leftRows.map Grid.ofRows
private theorem box11145_8_gram0_left_eq : splitChild? row11145Orientation.signs box11145_8_gram0_run0 0 0 4 7 (-121480594871319) false = box11145_8_gram0_left := by decide +kernel

private def box11145_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram0_run0 0 0 4 7 (-121480594871319) true).map Grid.toRows)
private def box11145_8_gram0_right : Option (Grid 12) := box11145_8_gram0_rightRows.map Grid.ofRows
private theorem box11145_8_gram0_right_eq : splitChild? row11145Orientation.signs box11145_8_gram0_run0 0 0 4 7 (-121480594871319) true = box11145_8_gram0_right := by decide +kernel

private def box11145_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram0_left.bind (run row11145Orientation.signs 1 0xb497))).map Grid.toRows)
private def box11145_8_gram1_run0 : Option (Grid 12) := box11145_8_gram1_run0Rows.map Grid.ofRows
private theorem box11145_8_gram1_run0_eq : (box11145_8_gram0_left.bind (run row11145Orientation.signs 1 0xb497)) = box11145_8_gram1_run0 := by decide +kernel

private theorem box11145_8_gram1_run : box11145_8_gram0_left.bind (run row11145Orientation.signs 1 0xb497) = box11145_8_gram1_run0 :=
  box11145_8_gram1_run0_eq

private def box11145_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram1_run0 0 0 3 4 (74848790773775) false).map Grid.toRows)
private def box11145_8_gram1_left : Option (Grid 12) := box11145_8_gram1_leftRows.map Grid.ofRows
private theorem box11145_8_gram1_left_eq : splitChild? row11145Orientation.signs box11145_8_gram1_run0 0 0 3 4 (74848790773775) false = box11145_8_gram1_left := by decide +kernel

private def box11145_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram1_run0 0 0 3 4 (74848790773775) true).map Grid.toRows)
private def box11145_8_gram1_right : Option (Grid 12) := box11145_8_gram1_rightRows.map Grid.ofRows
private theorem box11145_8_gram1_right_eq : splitChild? row11145Orientation.signs box11145_8_gram1_run0 0 0 3 4 (74848790773775) true = box11145_8_gram1_right := by decide +kernel

private theorem box11145_8_gram2_run : box11145_8_gram1_left.bind (run row11145Orientation.signs 0 0x0) = box11145_8_gram1_left :=
  run_from_zero row11145Orientation.signs 0 box11145_8_gram1_left

private def box11145_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram1_left 0 0 3 4 (48539912585933) false).map Grid.toRows)
private def box11145_8_gram2_left : Option (Grid 12) := box11145_8_gram2_leftRows.map Grid.ofRows
private theorem box11145_8_gram2_left_eq : splitChild? row11145Orientation.signs box11145_8_gram1_left 0 0 3 4 (48539912585933) false = box11145_8_gram2_left := by decide +kernel

private def box11145_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram1_left 0 0 3 4 (48539912585933) true).map Grid.toRows)
private def box11145_8_gram2_right : Option (Grid 12) := box11145_8_gram2_rightRows.map Grid.ofRows
private theorem box11145_8_gram2_right_eq : splitChild? row11145Orientation.signs box11145_8_gram1_left 0 0 3 4 (48539912585933) true = box11145_8_gram2_right := by decide +kernel

private def box11145_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram2_left.bind (run row11145Orientation.signs 32 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b271726192412130a287428692b5b294b2843284b4a39243824393428230b8a9b3a863a892b592a3a843a243b271324096a7b19763a4b194a67491748264748384734031))).map Grid.toRows)
private def box11145_8_gram3_run0 : Option (Grid 12) := box11145_8_gram3_run0Rows.map Grid.ofRows
private theorem box11145_8_gram3_run0_eq : (box11145_8_gram2_left.bind (run row11145Orientation.signs 32 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b271726192412130a287428692b5b294b2843284b4a39243824393428230b8a9b3a863a892b592a3a843a243b271324096a7b19763a4b194a67491748264748384734031)) = box11145_8_gram3_run0 := by decide +kernel

private def box11145_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram3_run0.bind (run row11145Orientation.signs 19 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b2717261))).map Grid.toRows)
private def box11145_8_gram3_run32 : Option (Grid 12) := box11145_8_gram3_run32Rows.map Grid.ofRows
private theorem box11145_8_gram3_run32_eq : (box11145_8_gram3_run0.bind (run row11145Orientation.signs 19 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b2717261)) = box11145_8_gram3_run32 := by decide +kernel

private theorem box11145_8_gram3_run : box11145_8_gram2_left.bind (run row11145Orientation.signs 51 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b271726192412130a287428692b5b294b2843284b4a39243824393428230b8a9b3a863a892b592a3a843a243b271324096a7b19763a4b194a67491748264748384734031) = box11145_8_gram3_run32 :=
  run_from_eq row11145Orientation.signs 32 19 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b271726192412130a287428692b5b294b2843284b4a39243824393428230b8a9b3a863a892b592a3a843a243b271324096a7b19763a4b194a67491748264748384734031 box11145_8_gram3_run0_eq (box11145_8_gram3_run32_eq)

def box11145_8_gram3 : Tree 12 := .close 51 0x92412130321032bab3a8ba97b897a89792b621b6b1949783b482b362964293429142b271726192412130a287428692b5b294b2843284b4a39243824393428230b8a9b3a863a892b592a3a843a243b271324096a7b19763a4b194a67491748264748384734031
private theorem box11145_8_gram3_checked : box11145_8_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_8_gram3_run (by decide +kernel)

private def box11145_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram2_right.bind (run row11145Orientation.signs 6 0x843232408230826484734031))).map Grid.toRows)
private def box11145_8_gram4_run0 : Option (Grid 12) := box11145_8_gram4_run0Rows.map Grid.ofRows
private theorem box11145_8_gram4_run0_eq : (box11145_8_gram2_right.bind (run row11145Orientation.signs 6 0x843232408230826484734031)) = box11145_8_gram4_run0 := by decide +kernel

private theorem box11145_8_gram4_run : box11145_8_gram2_right.bind (run row11145Orientation.signs 6 0x843232408230826484734031) = box11145_8_gram4_run0 :=
  box11145_8_gram4_run0_eq

def box11145_8_gram4 : Tree 12 := .close 6 0x843232408230826484734031
private theorem box11145_8_gram4_checked : box11145_8_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_8_gram4_run (by decide +kernel)

def box11145_8_gram2 : Tree 12 := .split 0 0x0 3 4 (48539912585933) box11145_8_gram3 box11145_8_gram4
private theorem box11145_8_gram2_checked : box11145_8_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_8_gram2_run box11145_8_gram2_left_eq box11145_8_gram2_right_eq box11145_8_gram3_checked box11145_8_gram4_checked

private def box11145_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram1_right.bind (run row11145Orientation.signs 3 0x938793749743))).map Grid.toRows)
private def box11145_8_gram5_run0 : Option (Grid 12) := box11145_8_gram5_run0Rows.map Grid.ofRows
private theorem box11145_8_gram5_run0_eq : (box11145_8_gram1_right.bind (run row11145Orientation.signs 3 0x938793749743)) = box11145_8_gram5_run0 := by decide +kernel

private theorem box11145_8_gram5_run : box11145_8_gram1_right.bind (run row11145Orientation.signs 3 0x938793749743) = box11145_8_gram5_run0 :=
  box11145_8_gram5_run0_eq

def box11145_8_gram5 : Tree 12 := .close 3 0x938793749743
private theorem box11145_8_gram5_checked : box11145_8_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_8_gram5_run (by decide +kernel)

def box11145_8_gram1 : Tree 12 := .split 1 0xb497 3 4 (74848790773775) box11145_8_gram2 box11145_8_gram5
private theorem box11145_8_gram1_checked : box11145_8_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_8_gram1_run box11145_8_gram1_left_eq box11145_8_gram1_right_eq box11145_8_gram2_checked box11145_8_gram5_checked

private def box11145_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram0_right.bind (run row11145Orientation.signs 11 0x92a392b6a26496baa674b274726474bab4a7b47672a4))).map Grid.toRows)
private def box11145_8_gram6_run0 : Option (Grid 12) := box11145_8_gram6_run0Rows.map Grid.ofRows
private theorem box11145_8_gram6_run0_eq : (box11145_8_gram0_right.bind (run row11145Orientation.signs 11 0x92a392b6a26496baa674b274726474bab4a7b47672a4)) = box11145_8_gram6_run0 := by decide +kernel

private theorem box11145_8_gram6_run : box11145_8_gram0_right.bind (run row11145Orientation.signs 11 0x92a392b6a26496baa674b274726474bab4a7b47672a4) = box11145_8_gram6_run0 :=
  box11145_8_gram6_run0_eq

private def box11145_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram6_run0 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11145_8_gram6_left : Option (Grid 12) := box11145_8_gram6_leftRows.map Grid.ofRows
private theorem box11145_8_gram6_left_eq : splitChild? row11145Orientation.signs box11145_8_gram6_run0 0 0 3 4 (102681399283098) false = box11145_8_gram6_left := by decide +kernel

private def box11145_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_8_gram6_run0 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11145_8_gram6_right : Option (Grid 12) := box11145_8_gram6_rightRows.map Grid.ofRows
private theorem box11145_8_gram6_right_eq : splitChild? row11145Orientation.signs box11145_8_gram6_run0 0 0 3 4 (102681399283098) true = box11145_8_gram6_right := by decide +kernel

private def box11145_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram6_left.bind (run row11145Orientation.signs 32 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276b19421949783927391729342726143212130321032bab3a9b3a8ba97b897a8979387b27497839342726121303210329492739342726121303210213032949342))).map Grid.toRows)
private def box11145_8_gram7_run0 : Option (Grid 12) := box11145_8_gram7_run0Rows.map Grid.ofRows
private theorem box11145_8_gram7_run0_eq : (box11145_8_gram6_left.bind (run row11145Orientation.signs 32 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276b19421949783927391729342726143212130321032bab3a9b3a8ba97b897a8979387b27497839342726121303210329492739342726121303210213032949342)) = box11145_8_gram7_run0 := by decide +kernel

private def box11145_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram7_run0.bind (run row11145Orientation.signs 19 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276))).map Grid.toRows)
private def box11145_8_gram7_run32 : Option (Grid 12) := box11145_8_gram7_run32Rows.map Grid.ofRows
private theorem box11145_8_gram7_run32_eq : (box11145_8_gram7_run0.bind (run row11145Orientation.signs 19 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276)) = box11145_8_gram7_run32 := by decide +kernel

private theorem box11145_8_gram7_run : box11145_8_gram6_left.bind (run row11145Orientation.signs 51 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276b19421949783927391729342726143212130321032bab3a9b3a8ba97b897a8979387b27497839342726121303210329492739342726121303210213032949342) = box11145_8_gram7_run32 :=
  run_from_eq row11145Orientation.signs 32 19 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276b19421949783927391729342726143212130321032bab3a9b3a8ba97b897a8979387b27497839342726121303210329492739342726121303210213032949342 box11145_8_gram7_run0_eq (box11145_8_gram7_run32_eq)

def box11145_8_gram7 : Tree 12 := .close 51 0x43b2b3a24392b3626342b432b2717261924143212130321032bab3a9b3a8ba97b89793874276b19421949783927391729342726143212130321032bab3a9b3a8ba97b897a8979387b27497839342726121303210329492739342726121303210213032949342
private theorem box11145_8_gram7_checked : box11145_8_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11145_8_gram7_run (by decide +kernel)

private def box11145_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_8_gram6_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_8_gram8_run0 : Option (Grid 12) := box11145_8_gram8_run0Rows.map Grid.ofRows
private theorem box11145_8_gram8_run0_eq : (box11145_8_gram6_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_8_gram8_run0 := by decide +kernel

private theorem box11145_8_gram8_run : box11145_8_gram6_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_8_gram8_run0 :=
  box11145_8_gram8_run0_eq

def box11145_8_gram8 : Tree 12 := .close 1 0x3041
private theorem box11145_8_gram8_checked : box11145_8_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11145_8_gram8_run (by decide +kernel)

def box11145_8_gram6 : Tree 12 := .split 11 0x92a392b6a26496baa674b274726474bab4a7b47672a4 3 4 (102681399283098) box11145_8_gram7 box11145_8_gram8
private theorem box11145_8_gram6_checked : box11145_8_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_8_gram6_run box11145_8_gram6_left_eq box11145_8_gram6_right_eq box11145_8_gram7_checked box11145_8_gram8_checked

def box11145_8_gram0 : Tree 12 := .split 27 0x938797ba95ba95b7ba97b897a89797ba75a9ba97321097baa8b795b7ba97214097bab8a975a995b7b387b176ba757261924140212140 4 7 (-121480594871319) box11145_8_gram1 box11145_8_gram6
private theorem box11145_8_gram0_checked : box11145_8_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_8_start = true :=
  Tree.checkToFrom_split_eq box11145_8_gram0_run box11145_8_gram0_left_eq box11145_8_gram0_right_eq box11145_8_gram1_checked box11145_8_gram6_checked

def box11145_8 : CoherenceTree 12 := .box box11145_8_gram0

theorem box11145_8_checked : box11145_8.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11145_8_gram0)
    box11145_8_start_eq box11145_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
