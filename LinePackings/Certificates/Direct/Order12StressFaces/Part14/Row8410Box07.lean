module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box8410_7_start : Option (Grid 12) := box8410_7_startRows.map Grid.ofRows
private theorem box8410_7_start_eq : (some (angleStart row8410Pattern row8410Cuts (206373934487043, 206743370393976))) = box8410_7_start := by decide +kernel

private def box8410_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_start.bind (run row8410Orientation.signs 32 0x32102130321021303210b5a872a5b685b475a865a265826565a8b5a6b2a6a865403165a8b685a285a8657143437121303210a4b965a8b5a682a6a285a475a8659574b1747143658221303210))).map Grid.toRows)
private def box8410_7_gram0_run0 : Option (Grid 12) := box8410_7_gram0_run0Rows.map Grid.ofRows
private theorem box8410_7_gram0_run0_eq : (box8410_7_start.bind (run row8410Orientation.signs 32 0x32102130321021303210b5a872a5b685b475a865a265826565a8b5a6b2a6a865403165a8b685a285a8657143437121303210a4b965a8b5a682a6a285a475a8659574b1747143658221303210)) = box8410_7_gram0_run0 := by decide +kernel

private def box8410_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram0_run0.bind (run row8410Orientation.signs 6 0x32102130321021303210b5a8))).map Grid.toRows)
private def box8410_7_gram0_run32 : Option (Grid 12) := box8410_7_gram0_run32Rows.map Grid.ofRows
private theorem box8410_7_gram0_run32_eq : (box8410_7_gram0_run0.bind (run row8410Orientation.signs 6 0x32102130321021303210b5a8)) = box8410_7_gram0_run32 := by decide +kernel

private theorem box8410_7_gram0_run : box8410_7_start.bind (run row8410Orientation.signs 38 0x32102130321021303210b5a872a5b685b475a865a265826565a8b5a6b2a6a865403165a8b685a285a8657143437121303210a4b965a8b5a682a6a285a475a8659574b1747143658221303210) = box8410_7_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 6 0x32102130321021303210b5a872a5b685b475a865a265826565a8b5a6b2a6a865403165a8b685a285a8657143437121303210a4b965a8b5a682a6a285a475a8659574b1747143658221303210 box8410_7_gram0_run0_eq (box8410_7_gram0_run32_eq)

private def box8410_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram0_run32 0 0 1 11 (70985841494688) false).map Grid.toRows)
private def box8410_7_gram0_left : Option (Grid 12) := box8410_7_gram0_leftRows.map Grid.ofRows
private theorem box8410_7_gram0_left_eq : splitChild? row8410Orientation.signs box8410_7_gram0_run32 0 0 1 11 (70985841494688) false = box8410_7_gram0_left := by decide +kernel

private def box8410_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram0_run32 0 0 1 11 (70985841494688) true).map Grid.toRows)
private def box8410_7_gram0_right : Option (Grid 12) := box8410_7_gram0_rightRows.map Grid.ofRows
private theorem box8410_7_gram0_right_eq : splitChild? row8410Orientation.signs box8410_7_gram0_run32 0 0 1 11 (70985841494688) true = box8410_7_gram0_right := by decide +kernel

private def box8410_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram0_left.bind (run row8410Orientation.signs 9 0x7143a05243715074a0737031b174715451b9))).map Grid.toRows)
private def box8410_7_gram1_run0 : Option (Grid 12) := box8410_7_gram1_run0Rows.map Grid.ofRows
private theorem box8410_7_gram1_run0_eq : (box8410_7_gram0_left.bind (run row8410Orientation.signs 9 0x7143a05243715074a0737031b174715451b9)) = box8410_7_gram1_run0 := by decide +kernel

private theorem box8410_7_gram1_run : box8410_7_gram0_left.bind (run row8410Orientation.signs 9 0x7143a05243715074a0737031b174715451b9) = box8410_7_gram1_run0 :=
  box8410_7_gram1_run0_eq

private def box8410_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram1_run0 0 0 1 11 (5870784548842) false).map Grid.toRows)
private def box8410_7_gram1_left : Option (Grid 12) := box8410_7_gram1_leftRows.map Grid.ofRows
private theorem box8410_7_gram1_left_eq : splitChild? row8410Orientation.signs box8410_7_gram1_run0 0 0 1 11 (5870784548842) false = box8410_7_gram1_left := by decide +kernel

private def box8410_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram1_run0 0 0 1 11 (5870784548842) true).map Grid.toRows)
private def box8410_7_gram1_right : Option (Grid 12) := box8410_7_gram1_rightRows.map Grid.ofRows
private theorem box8410_7_gram1_right_eq : splitChild? row8410Orientation.signs box8410_7_gram1_run0 0 0 1 11 (5870784548842) true = box8410_7_gram1_right := by decide +kernel

private def box8410_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491))).map Grid.toRows)
private def box8410_7_gram2_run0 : Option (Grid 12) := box8410_7_gram2_run0Rows.map Grid.ofRows
private theorem box8410_7_gram2_run0_eq : (box8410_7_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491)) = box8410_7_gram2_run0 := by decide +kernel

private theorem box8410_7_gram2_run : box8410_7_gram1_left.bind (run row8410Orientation.signs 7 0xa154a4b9a1b9a4b7a1b771b4b491) = box8410_7_gram2_run0 :=
  box8410_7_gram2_run0_eq

def box8410_7_gram2 : Tree 12 := .close 7 0xa154a4b9a1b9a4b7a1b771b4b491
private theorem box8410_7_gram2_checked : box8410_7_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box8410_7_gram2_run (by decide +kernel)

private def box8410_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram1_right.bind (run row8410Orientation.signs 3 0xa491a1b9a1b7))).map Grid.toRows)
private def box8410_7_gram3_run0 : Option (Grid 12) := box8410_7_gram3_run0Rows.map Grid.ofRows
private theorem box8410_7_gram3_run0_eq : (box8410_7_gram1_right.bind (run row8410Orientation.signs 3 0xa491a1b9a1b7)) = box8410_7_gram3_run0 := by decide +kernel

private theorem box8410_7_gram3_run : box8410_7_gram1_right.bind (run row8410Orientation.signs 3 0xa491a1b9a1b7) = box8410_7_gram3_run0 :=
  box8410_7_gram3_run0_eq

private def box8410_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram3_run0 0 0 4 11 (73189559083164) false).map Grid.toRows)
private def box8410_7_gram3_left : Option (Grid 12) := box8410_7_gram3_leftRows.map Grid.ofRows
private theorem box8410_7_gram3_left_eq : splitChild? row8410Orientation.signs box8410_7_gram3_run0 0 0 4 11 (73189559083164) false = box8410_7_gram3_left := by decide +kernel

private def box8410_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram3_run0 0 0 4 11 (73189559083164) true).map Grid.toRows)
private def box8410_7_gram3_right : Option (Grid 12) := box8410_7_gram3_rightRows.map Grid.ofRows
private theorem box8410_7_gram3_right_eq : splitChild? row8410Orientation.signs box8410_7_gram3_run0 0 0 4 11 (73189559083164) true = box8410_7_gram3_right := by decide +kernel

private def box8410_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram3_left.bind (run row8410Orientation.signs 19 0x20a550744073a24343b1b3a140a1b371a031703171ba74a9b1a942a5a154a4b951b9958698b4))).map Grid.toRows)
private def box8410_7_gram4_run0 : Option (Grid 12) := box8410_7_gram4_run0Rows.map Grid.ofRows
private theorem box8410_7_gram4_run0_eq : (box8410_7_gram3_left.bind (run row8410Orientation.signs 19 0x20a550744073a24343b1b3a140a1b371a031703171ba74a9b1a942a5a154a4b951b9958698b4)) = box8410_7_gram4_run0 := by decide +kernel

private theorem box8410_7_gram4_run : box8410_7_gram3_left.bind (run row8410Orientation.signs 19 0x20a550744073a24343b1b3a140a1b371a031703171ba74a9b1a942a5a154a4b951b9958698b4) = box8410_7_gram4_run0 :=
  box8410_7_gram4_run0_eq

def box8410_7_gram4 : Tree 12 := .close 19 0x20a550744073a24343b1b3a140a1b371a031703171ba74a9b1a942a5a154a4b951b9958698b4
private theorem box8410_7_gram4_checked : box8410_7_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box8410_7_gram4_run (by decide +kernel)

private def box8410_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram3_right.bind (run row8410Orientation.signs 13 0x312021a881b432a4a154b4914371a4b942b971b951b7b194b574))).map Grid.toRows)
private def box8410_7_gram5_run0 : Option (Grid 12) := box8410_7_gram5_run0Rows.map Grid.ofRows
private theorem box8410_7_gram5_run0_eq : (box8410_7_gram3_right.bind (run row8410Orientation.signs 13 0x312021a881b432a4a154b4914371a4b942b971b951b7b194b574)) = box8410_7_gram5_run0 := by decide +kernel

private theorem box8410_7_gram5_run : box8410_7_gram3_right.bind (run row8410Orientation.signs 13 0x312021a881b432a4a154b4914371a4b942b971b951b7b194b574) = box8410_7_gram5_run0 :=
  box8410_7_gram5_run0_eq

def box8410_7_gram5 : Tree 12 := .close 13 0x312021a881b432a4a154b4914371a4b942b971b951b7b194b574
private theorem box8410_7_gram5_checked : box8410_7_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box8410_7_gram5_run (by decide +kernel)

def box8410_7_gram3 : Tree 12 := .split 3 0xa491a1b9a1b7 4 11 (73189559083164) box8410_7_gram4 box8410_7_gram5
private theorem box8410_7_gram3_checked : box8410_7_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box8410_7_gram3_run box8410_7_gram3_left_eq box8410_7_gram3_right_eq box8410_7_gram4_checked box8410_7_gram5_checked

def box8410_7_gram1 : Tree 12 := .split 9 0x7143a05243715074a0737031b174715451b9 1 11 (5870784548842) box8410_7_gram2 box8410_7_gram3
private theorem box8410_7_gram1_checked : box8410_7_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box8410_7_gram1_run box8410_7_gram1_left_eq box8410_7_gram1_right_eq box8410_7_gram2_checked box8410_7_gram3_checked

private theorem box8410_7_gram6_run : box8410_7_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_7_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_7_gram0_right

private def box8410_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram0_right 0 0 1 11 (138864605944332) false).map Grid.toRows)
private def box8410_7_gram6_left : Option (Grid 12) := box8410_7_gram6_leftRows.map Grid.ofRows
private theorem box8410_7_gram6_left_eq : splitChild? row8410Orientation.signs box8410_7_gram0_right 0 0 1 11 (138864605944332) false = box8410_7_gram6_left := by decide +kernel

private def box8410_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram0_right 0 0 1 11 (138864605944332) true).map Grid.toRows)
private def box8410_7_gram6_right : Option (Grid 12) := box8410_7_gram6_rightRows.map Grid.ofRows
private theorem box8410_7_gram6_right_eq : splitChild? row8410Orientation.signs box8410_7_gram0_right 0 0 1 11 (138864605944332) true = box8410_7_gram6_right := by decide +kernel

private def box8410_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram6_left.bind (run row8410Orientation.signs 19 0x1073705272407230321042a54075a243a43270313240214071304320421040755074703171b9))).map Grid.toRows)
private def box8410_7_gram7_run0 : Option (Grid 12) := box8410_7_gram7_run0Rows.map Grid.ofRows
private theorem box8410_7_gram7_run0_eq : (box8410_7_gram6_left.bind (run row8410Orientation.signs 19 0x1073705272407230321042a54075a243a43270313240214071304320421040755074703171b9)) = box8410_7_gram7_run0 := by decide +kernel

private theorem box8410_7_gram7_run : box8410_7_gram6_left.bind (run row8410Orientation.signs 19 0x1073705272407230321042a54075a243a43270313240214071304320421040755074703171b9) = box8410_7_gram7_run0 :=
  box8410_7_gram7_run0_eq

def box8410_7_gram7 : Tree 12 := .close 19 0x1073705272407230321042a54075a243a43270313240214071304320421040755074703171b9
private theorem box8410_7_gram7_checked : box8410_7_gram7.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box8410_7_gram7_run (by decide +kernel)

private def box8410_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341))).map Grid.toRows)
private def box8410_7_gram8_run0 : Option (Grid 12) := box8410_7_gram8_run0Rows.map Grid.ofRows
private theorem box8410_7_gram8_run0_eq : (box8410_7_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341)) = box8410_7_gram8_run0 := by decide +kernel

private theorem box8410_7_gram8_run : box8410_7_gram6_right.bind (run row8410Orientation.signs 2 0x93bab341) = box8410_7_gram8_run0 :=
  box8410_7_gram8_run0_eq

private def box8410_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram8_run0 0 0 4 11 (78009621040361) false).map Grid.toRows)
private def box8410_7_gram8_left : Option (Grid 12) := box8410_7_gram8_leftRows.map Grid.ofRows
private theorem box8410_7_gram8_left_eq : splitChild? row8410Orientation.signs box8410_7_gram8_run0 0 0 4 11 (78009621040361) false = box8410_7_gram8_left := by decide +kernel

private def box8410_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_7_gram8_run0 0 0 4 11 (78009621040361) true).map Grid.toRows)
private def box8410_7_gram8_right : Option (Grid 12) := box8410_7_gram8_rightRows.map Grid.ofRows
private theorem box8410_7_gram8_right_eq : splitChild? row8410Orientation.signs box8410_7_gram8_run0 0 0 4 11 (78009621040361) true = box8410_7_gram8_right := by decide +kernel

private def box8410_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_7_gram9_run0 : Option (Grid 12) := box8410_7_gram9_run0Rows.map Grid.ofRows
private theorem box8410_7_gram9_run0_eq : (box8410_7_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341)) = box8410_7_gram9_run0 := by decide +kernel

private theorem box8410_7_gram9_run : box8410_7_gram8_left.bind (run row8410Orientation.signs 10 0xb174b193714343b1b341b43143a9a4b793b7b341) = box8410_7_gram9_run0 :=
  box8410_7_gram9_run0_eq

def box8410_7_gram9 : Tree 12 := .close 10 0xb174b193714343b1b341b43143a9a4b793b7b341
private theorem box8410_7_gram9_checked : box8410_7_gram9.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box8410_7_gram9_run (by decide +kernel)

private def box8410_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_7_gram8_right.bind (run row8410Orientation.signs 24 0x403143214021324021304320427532a4a24343a272413241213074a942a9729642a5a46576a432a4a4b964b942b964b8))).map Grid.toRows)
private def box8410_7_gram10_run0 : Option (Grid 12) := box8410_7_gram10_run0Rows.map Grid.ofRows
private theorem box8410_7_gram10_run0_eq : (box8410_7_gram8_right.bind (run row8410Orientation.signs 24 0x403143214021324021304320427532a4a24343a272413241213074a942a9729642a5a46576a432a4a4b964b942b964b8)) = box8410_7_gram10_run0 := by decide +kernel

private theorem box8410_7_gram10_run : box8410_7_gram8_right.bind (run row8410Orientation.signs 24 0x403143214021324021304320427532a4a24343a272413241213074a942a9729642a5a46576a432a4a4b964b942b964b8) = box8410_7_gram10_run0 :=
  box8410_7_gram10_run0_eq

def box8410_7_gram10 : Tree 12 := .close 24 0x403143214021324021304320427532a4a24343a272413241213074a942a9729642a5a46576a432a4a4b964b942b964b8
private theorem box8410_7_gram10_checked : box8410_7_gram10.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box8410_7_gram10_run (by decide +kernel)

def box8410_7_gram8 : Tree 12 := .split 2 0x93bab341 4 11 (78009621040361) box8410_7_gram9 box8410_7_gram10
private theorem box8410_7_gram8_checked : box8410_7_gram8.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box8410_7_gram8_run box8410_7_gram8_left_eq box8410_7_gram8_right_eq box8410_7_gram9_checked box8410_7_gram10_checked

def box8410_7_gram6 : Tree 12 := .split 0 0x0 1 11 (138864605944332) box8410_7_gram7 box8410_7_gram8
private theorem box8410_7_gram6_checked : box8410_7_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_7_gram6_run box8410_7_gram6_left_eq box8410_7_gram6_right_eq box8410_7_gram7_checked box8410_7_gram8_checked

def box8410_7_gram0 : Tree 12 := .split 38 0x32102130321021303210b5a872a5b685b475a865a265826565a8b5a6b2a6a865403165a8b685a285a8657143437121303210a4b965a8b5a682a6a285a475a8659574b1747143658221303210 1 11 (70985841494688) box8410_7_gram1 box8410_7_gram6
private theorem box8410_7_gram0_checked : box8410_7_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_7_start = true :=
  Tree.checkToFrom_split_eq box8410_7_gram0_run box8410_7_gram0_left_eq box8410_7_gram0_right_eq box8410_7_gram1_checked box8410_7_gram6_checked

def box8410_7 : CoherenceTree 12 := .box box8410_7_gram0

theorem box8410_7_checked : box8410_7.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box8410_7_gram0)
    box8410_7_start_eq box8410_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
