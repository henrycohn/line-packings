module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27084_1_start : Option (Grid 12) := box27084_1_startRows.map Grid.ofRows
private theorem box27084_1_start_eq : (some (angleStart row27084Pattern row27084Cuts (204157319045446, 204526754952379))) = box27084_1_start := by decide +kernel

private def box27084_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_start.bind (run row27084Orientation.signs 16 0xa972a253b982829195815021321085a321504297a5b3a0439381904150212150))).map Grid.toRows)
private def box27084_1_gram0_run0 : Option (Grid 12) := box27084_1_gram0_run0Rows.map Grid.ofRows
private theorem box27084_1_gram0_run0_eq : (box27084_1_start.bind (run row27084Orientation.signs 16 0xa972a253b982829195815021321085a321504297a5b3a0439381904150212150)) = box27084_1_gram0_run0 := by decide +kernel

private theorem box27084_1_gram0_run : box27084_1_start.bind (run row27084Orientation.signs 16 0xa972a253b982829195815021321085a321504297a5b3a0439381904150212150) = box27084_1_gram0_run0 :=
  box27084_1_gram0_run0_eq

private def box27084_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram0_run0 0 0 0 6 (111192209133547) false).map Grid.toRows)
private def box27084_1_gram0_left : Option (Grid 12) := box27084_1_gram0_leftRows.map Grid.ofRows
private theorem box27084_1_gram0_left_eq : splitChild? row27084Orientation.signs box27084_1_gram0_run0 0 0 0 6 (111192209133547) false = box27084_1_gram0_left := by decide +kernel

private def box27084_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram0_run0 0 0 0 6 (111192209133547) true).map Grid.toRows)
private def box27084_1_gram0_right : Option (Grid 12) := box27084_1_gram0_rightRows.map Grid.ofRows
private theorem box27084_1_gram0_right_eq : splitChild? row27084Orientation.signs box27084_1_gram0_run0 0 0 0 6 (111192209133547) true = box27084_1_gram0_right := by decide +kernel

private def box27084_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram0_left.bind (run row27084Orientation.signs 27 0xb175b1927192b952b781b281b25195212130321032ba95b8b198b2837192b9828291213032bab1a8a2b3b2a3b2833210829121909062))).map Grid.toRows)
private def box27084_1_gram1_run0 : Option (Grid 12) := box27084_1_gram1_run0Rows.map Grid.ofRows
private theorem box27084_1_gram1_run0_eq : (box27084_1_gram0_left.bind (run row27084Orientation.signs 27 0xb175b1927192b952b781b281b25195212130321032ba95b8b198b2837192b9828291213032bab1a8a2b3b2a3b2833210829121909062)) = box27084_1_gram1_run0 := by decide +kernel

private theorem box27084_1_gram1_run : box27084_1_gram0_left.bind (run row27084Orientation.signs 27 0xb175b1927192b952b781b281b25195212130321032ba95b8b198b2837192b9828291213032bab1a8a2b3b2a3b2833210829121909062) = box27084_1_gram1_run0 :=
  box27084_1_gram1_run0_eq

def box27084_1_gram1 : Tree 12 := .close 27 0xb175b1927192b952b781b281b25195212130321032ba95b8b198b2837192b9828291213032bab1a8a2b3b2a3b2833210829121909062
private theorem box27084_1_gram1_checked : box27084_1_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27084_1_gram1_run (by decide +kernel)

private def box27084_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram0_right.bind (run row27084Orientation.signs 6 0x64a884a0b0a380a3b062a062))).map Grid.toRows)
private def box27084_1_gram2_run0 : Option (Grid 12) := box27084_1_gram2_run0Rows.map Grid.ofRows
private theorem box27084_1_gram2_run0_eq : (box27084_1_gram0_right.bind (run row27084Orientation.signs 6 0x64a884a0b0a380a3b062a062)) = box27084_1_gram2_run0 := by decide +kernel

private theorem box27084_1_gram2_run : box27084_1_gram0_right.bind (run row27084Orientation.signs 6 0x64a884a0b0a380a3b062a062) = box27084_1_gram2_run0 :=
  box27084_1_gram2_run0_eq

private def box27084_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram2_run0 0 0 4 6 (-115690725085736) false).map Grid.toRows)
private def box27084_1_gram2_left : Option (Grid 12) := box27084_1_gram2_leftRows.map Grid.ofRows
private theorem box27084_1_gram2_left_eq : splitChild? row27084Orientation.signs box27084_1_gram2_run0 0 0 4 6 (-115690725085736) false = box27084_1_gram2_left := by decide +kernel

private def box27084_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram2_run0 0 0 4 6 (-115690725085736) true).map Grid.toRows)
private def box27084_1_gram2_right : Option (Grid 12) := box27084_1_gram2_rightRows.map Grid.ofRows
private theorem box27084_1_gram2_right_eq : splitChild? row27084Orientation.signs box27084_1_gram2_run0 0 0 4 6 (-115690725085736) true = box27084_1_gram2_right := by decide +kernel

private theorem box27084_1_gram3_run : box27084_1_gram2_left.bind (run row27084Orientation.signs 0 0x0) = box27084_1_gram2_left :=
  run_from_zero row27084Orientation.signs 0 box27084_1_gram2_left

private def box27084_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram2_left 0 0 0 6 (157859482042963) false).map Grid.toRows)
private def box27084_1_gram3_left : Option (Grid 12) := box27084_1_gram3_leftRows.map Grid.ofRows
private theorem box27084_1_gram3_left_eq : splitChild? row27084Orientation.signs box27084_1_gram2_left 0 0 0 6 (157859482042963) false = box27084_1_gram3_left := by decide +kernel

private def box27084_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram2_left 0 0 0 6 (157859482042963) true).map Grid.toRows)
private def box27084_1_gram3_right : Option (Grid 12) := box27084_1_gram3_rightRows.map Grid.ofRows
private theorem box27084_1_gram3_right_eq : splitChild? row27084Orientation.signs box27084_1_gram2_left 0 0 0 6 (157859482042963) true = box27084_1_gram3_right := by decide +kernel

private def box27084_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram3_left.bind (run row27084Orientation.signs 12 0x91b8b9a8b1a8ba98b9a3a940a140a13090b660a4b0a3a062))).map Grid.toRows)
private def box27084_1_gram4_run0 : Option (Grid 12) := box27084_1_gram4_run0Rows.map Grid.ofRows
private theorem box27084_1_gram4_run0_eq : (box27084_1_gram3_left.bind (run row27084Orientation.signs 12 0x91b8b9a8b1a8ba98b9a3a940a140a13090b660a4b0a3a062)) = box27084_1_gram4_run0 := by decide +kernel

private theorem box27084_1_gram4_run : box27084_1_gram3_left.bind (run row27084Orientation.signs 12 0x91b8b9a8b1a8ba98b9a3a940a140a13090b660a4b0a3a062) = box27084_1_gram4_run0 :=
  box27084_1_gram4_run0_eq

def box27084_1_gram4 : Tree 12 := .close 12 0x91b8b9a8b1a8ba98b9a3a940a140a13090b660a4b0a3a062
private theorem box27084_1_gram4_checked : box27084_1_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27084_1_gram4_run (by decide +kernel)

private def box27084_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram3_right.bind (run row27084Orientation.signs 5 0xa2533210216061406120))).map Grid.toRows)
private def box27084_1_gram5_run0 : Option (Grid 12) := box27084_1_gram5_run0Rows.map Grid.ofRows
private theorem box27084_1_gram5_run0_eq : (box27084_1_gram3_right.bind (run row27084Orientation.signs 5 0xa2533210216061406120)) = box27084_1_gram5_run0 := by decide +kernel

private theorem box27084_1_gram5_run : box27084_1_gram3_right.bind (run row27084Orientation.signs 5 0xa2533210216061406120) = box27084_1_gram5_run0 :=
  box27084_1_gram5_run0_eq

private def box27084_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram5_run0 0 0 4 6 (-160108740019058) false).map Grid.toRows)
private def box27084_1_gram5_left : Option (Grid 12) := box27084_1_gram5_leftRows.map Grid.ofRows
private theorem box27084_1_gram5_left_eq : splitChild? row27084Orientation.signs box27084_1_gram5_run0 0 0 4 6 (-160108740019058) false = box27084_1_gram5_left := by decide +kernel

private def box27084_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram5_run0 0 0 4 6 (-160108740019058) true).map Grid.toRows)
private def box27084_1_gram5_right : Option (Grid 12) := box27084_1_gram5_rightRows.map Grid.ofRows
private theorem box27084_1_gram5_right_eq : splitChild? row27084Orientation.signs box27084_1_gram5_run0 0 0 4 6 (-160108740019058) true = box27084_1_gram5_right := by decide +kernel

private def box27084_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram5_left.bind (run row27084Orientation.signs 14 0xa09790a4a094a9649043709293ba64a9a9b890b6b986a96486916140))).map Grid.toRows)
private def box27084_1_gram6_run0 : Option (Grid 12) := box27084_1_gram6_run0Rows.map Grid.ofRows
private theorem box27084_1_gram6_run0_eq : (box27084_1_gram5_left.bind (run row27084Orientation.signs 14 0xa09790a4a094a9649043709293ba64a9a9b890b6b986a96486916140)) = box27084_1_gram6_run0 := by decide +kernel

private theorem box27084_1_gram6_run : box27084_1_gram5_left.bind (run row27084Orientation.signs 14 0xa09790a4a094a9649043709293ba64a9a9b890b6b986a96486916140) = box27084_1_gram6_run0 :=
  box27084_1_gram6_run0_eq

def box27084_1_gram6 : Tree 12 := .close 14 0xa09790a4a094a9649043709293ba64a9a9b890b6b986a96486916140
private theorem box27084_1_gram6_checked : box27084_1_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_1_gram6_run (by decide +kernel)

private def box27084_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram5_right.bind (run row27084Orientation.signs 6 0x3142324142313240214042a6))).map Grid.toRows)
private def box27084_1_gram7_run0 : Option (Grid 12) := box27084_1_gram7_run0Rows.map Grid.ofRows
private theorem box27084_1_gram7_run0_eq : (box27084_1_gram5_right.bind (run row27084Orientation.signs 6 0x3142324142313240214042a6)) = box27084_1_gram7_run0 := by decide +kernel

private theorem box27084_1_gram7_run : box27084_1_gram5_right.bind (run row27084Orientation.signs 6 0x3142324142313240214042a6) = box27084_1_gram7_run0 :=
  box27084_1_gram7_run0_eq

def box27084_1_gram7 : Tree 12 := .close 6 0x3142324142313240214042a6
private theorem box27084_1_gram7_checked : box27084_1_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27084_1_gram7_run (by decide +kernel)

def box27084_1_gram5 : Tree 12 := .split 5 0xa2533210216061406120 4 6 (-160108740019058) box27084_1_gram6 box27084_1_gram7
private theorem box27084_1_gram5_checked : box27084_1_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27084_1_gram5_run box27084_1_gram5_left_eq box27084_1_gram5_right_eq box27084_1_gram6_checked box27084_1_gram7_checked

def box27084_1_gram3 : Tree 12 := .split 0 0x0 0 6 (157859482042963) box27084_1_gram4 box27084_1_gram5
private theorem box27084_1_gram3_checked : box27084_1_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27084_1_gram3_run box27084_1_gram3_left_eq box27084_1_gram3_right_eq box27084_1_gram4_checked box27084_1_gram5_checked

private def box27084_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram2_right.bind (run row27084Orientation.signs 28 0x9043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b043b4a6429690a4a964))).map Grid.toRows)
private def box27084_1_gram8_run0 : Option (Grid 12) := box27084_1_gram8_run0Rows.map Grid.ofRows
private theorem box27084_1_gram8_run0_eq : (box27084_1_gram2_right.bind (run row27084Orientation.signs 28 0x9043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b043b4a6429690a4a964)) = box27084_1_gram8_run0 := by decide +kernel

private theorem box27084_1_gram8_run : box27084_1_gram2_right.bind (run row27084Orientation.signs 28 0x9043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b043b4a6429690a4a964) = box27084_1_gram8_run0 :=
  box27084_1_gram8_run0_eq

private def box27084_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram8_run0 0 0 0 6 (157859482042963) false).map Grid.toRows)
private def box27084_1_gram8_left : Option (Grid 12) := box27084_1_gram8_leftRows.map Grid.ofRows
private theorem box27084_1_gram8_left_eq : splitChild? row27084Orientation.signs box27084_1_gram8_run0 0 0 0 6 (157859482042963) false = box27084_1_gram8_left := by decide +kernel

private def box27084_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_1_gram8_run0 0 0 0 6 (157859482042963) true).map Grid.toRows)
private def box27084_1_gram8_right : Option (Grid 12) := box27084_1_gram8_rightRows.map Grid.ofRows
private theorem box27084_1_gram8_right_eq : splitChild? row27084Orientation.signs box27084_1_gram8_run0 0 0 0 6 (157859482042963) true = box27084_1_gram8_right := by decide +kernel

private def box27084_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram8_left.bind (run row27084Orientation.signs 4 0x90b690a690a4a062))).map Grid.toRows)
private def box27084_1_gram9_run0 : Option (Grid 12) := box27084_1_gram9_run0Rows.map Grid.ofRows
private theorem box27084_1_gram9_run0_eq : (box27084_1_gram8_left.bind (run row27084Orientation.signs 4 0x90b690a690a4a062)) = box27084_1_gram9_run0 := by decide +kernel

private theorem box27084_1_gram9_run : box27084_1_gram8_left.bind (run row27084Orientation.signs 4 0x90b690a690a4a062) = box27084_1_gram9_run0 :=
  box27084_1_gram9_run0_eq

def box27084_1_gram9 : Tree 12 := .close 4 0x90b690a690a4a062
private theorem box27084_1_gram9_checked : box27084_1_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27084_1_gram9_run (by decide +kernel)

private def box27084_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_1_gram8_right.bind (run row27084Orientation.signs 21 0xa762764064207064749264927642423174a07430213076203210a09470923270215050a790b670927062))).map Grid.toRows)
private def box27084_1_gram10_run0 : Option (Grid 12) := box27084_1_gram10_run0Rows.map Grid.ofRows
private theorem box27084_1_gram10_run0_eq : (box27084_1_gram8_right.bind (run row27084Orientation.signs 21 0xa762764064207064749264927642423174a07430213076203210a09470923270215050a790b670927062)) = box27084_1_gram10_run0 := by decide +kernel

private theorem box27084_1_gram10_run : box27084_1_gram8_right.bind (run row27084Orientation.signs 21 0xa762764064207064749264927642423174a07430213076203210a09470923270215050a790b670927062) = box27084_1_gram10_run0 :=
  box27084_1_gram10_run0_eq

def box27084_1_gram10 : Tree 12 := .close 21 0xa762764064207064749264927642423174a07430213076203210a09470923270215050a790b670927062
private theorem box27084_1_gram10_checked : box27084_1_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27084_1_gram10_run (by decide +kernel)

def box27084_1_gram8 : Tree 12 := .split 28 0x9043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b9a393409043935295b8b043b4a6429690a4a964 0 6 (157859482042963) box27084_1_gram9 box27084_1_gram10
private theorem box27084_1_gram8_checked : box27084_1_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27084_1_gram8_run box27084_1_gram8_left_eq box27084_1_gram8_right_eq box27084_1_gram9_checked box27084_1_gram10_checked

def box27084_1_gram2 : Tree 12 := .split 6 0x64a884a0b0a380a3b062a062 4 6 (-115690725085736) box27084_1_gram3 box27084_1_gram8
private theorem box27084_1_gram2_checked : box27084_1_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_1_gram2_run box27084_1_gram2_left_eq box27084_1_gram2_right_eq box27084_1_gram3_checked box27084_1_gram8_checked

def box27084_1_gram0 : Tree 12 := .split 16 0xa972a253b982829195815021321085a321504297a5b3a0439381904150212150 0 6 (111192209133547) box27084_1_gram1 box27084_1_gram2
private theorem box27084_1_gram0_checked : box27084_1_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_1_start = true :=
  Tree.checkToFrom_split_eq box27084_1_gram0_run box27084_1_gram0_left_eq box27084_1_gram0_right_eq box27084_1_gram1_checked box27084_1_gram2_checked

def box27084_1 : CoherenceTree 12 := .box box27084_1_gram0

theorem box27084_1_checked : box27084_1.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27084_1_gram0)
    box27084_1_start_eq box27084_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
