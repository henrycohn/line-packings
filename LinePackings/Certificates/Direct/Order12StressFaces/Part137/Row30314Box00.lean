module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30314_0_start : Option (Grid 12) := box30314_0_startRows.map Grid.ofRows
private theorem box30314_0_start_eq : (some (angleStart row30314Pattern row30314Cuts (203787883138514, 204157319045446))) = box30314_0_start := by decide +kernel

private def box30314_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_start.bind (run row30314Orientation.signs 2 0xb296b185))).map Grid.toRows)
private def box30314_0_gram0_run0 : Option (Grid 12) := box30314_0_gram0_run0Rows.map Grid.ofRows
private theorem box30314_0_gram0_run0_eq : (box30314_0_start.bind (run row30314Orientation.signs 2 0xb296b185)) = box30314_0_gram0_run0 := by decide +kernel

private theorem box30314_0_gram0_run : box30314_0_start.bind (run row30314Orientation.signs 2 0xb296b185) = box30314_0_gram0_run0 :=
  box30314_0_gram0_run0_eq

private def box30314_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram0_run0 0 0 8 9 (108883598559678) false).map Grid.toRows)
private def box30314_0_gram0_left : Option (Grid 12) := box30314_0_gram0_leftRows.map Grid.ofRows
private theorem box30314_0_gram0_left_eq : splitChild? row30314Orientation.signs box30314_0_gram0_run0 0 0 8 9 (108883598559678) false = box30314_0_gram0_left := by decide +kernel

private def box30314_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram0_run0 0 0 8 9 (108883598559678) true).map Grid.toRows)
private def box30314_0_gram0_right : Option (Grid 12) := box30314_0_gram0_rightRows.map Grid.ofRows
private theorem box30314_0_gram0_right_eq : splitChild? row30314Orientation.signs box30314_0_gram0_run0 0 0 8 9 (108883598559678) true = box30314_0_gram0_right := by decide +kernel

private def box30314_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_0_gram1_run0 : Option (Grid 12) := box30314_0_gram1_run0Rows.map Grid.ofRows
private theorem box30314_0_gram1_run0_eq : (box30314_0_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_0_gram1_run0 := by decide +kernel

private theorem box30314_0_gram1_run : box30314_0_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_0_gram1_run0 :=
  box30314_0_gram1_run0_eq

private def box30314_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram1_run0 0 0 9 10 (111320701832466) false).map Grid.toRows)
private def box30314_0_gram1_left : Option (Grid 12) := box30314_0_gram1_leftRows.map Grid.ofRows
private theorem box30314_0_gram1_left_eq : splitChild? row30314Orientation.signs box30314_0_gram1_run0 0 0 9 10 (111320701832466) false = box30314_0_gram1_left := by decide +kernel

private def box30314_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram1_run0 0 0 9 10 (111320701832466) true).map Grid.toRows)
private def box30314_0_gram1_right : Option (Grid 12) := box30314_0_gram1_rightRows.map Grid.ofRows
private theorem box30314_0_gram1_right_eq : splitChild? row30314Orientation.signs box30314_0_gram1_run0 0 0 9 10 (111320701832466) true = box30314_0_gram1_right := by decide +kernel

private def box30314_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram1_left.bind (run row30314Orientation.signs 6 0x312075a921a991a5a19591a4))).map Grid.toRows)
private def box30314_0_gram2_run0 : Option (Grid 12) := box30314_0_gram2_run0Rows.map Grid.ofRows
private theorem box30314_0_gram2_run0_eq : (box30314_0_gram1_left.bind (run row30314Orientation.signs 6 0x312075a921a991a5a19591a4)) = box30314_0_gram2_run0 := by decide +kernel

private theorem box30314_0_gram2_run : box30314_0_gram1_left.bind (run row30314Orientation.signs 6 0x312075a921a991a5a19591a4) = box30314_0_gram2_run0 :=
  box30314_0_gram2_run0_eq

private def box30314_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram2_run0 0 0 8 9 (61246738316794) false).map Grid.toRows)
private def box30314_0_gram2_left : Option (Grid 12) := box30314_0_gram2_leftRows.map Grid.ofRows
private theorem box30314_0_gram2_left_eq : splitChild? row30314Orientation.signs box30314_0_gram2_run0 0 0 8 9 (61246738316794) false = box30314_0_gram2_left := by decide +kernel

private def box30314_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram2_run0 0 0 8 9 (61246738316794) true).map Grid.toRows)
private def box30314_0_gram2_right : Option (Grid 12) := box30314_0_gram2_rightRows.map Grid.ofRows
private theorem box30314_0_gram2_right_eq : splitChild? row30314Orientation.signs box30314_0_gram2_run0 0 0 8 9 (61246738316794) true = box30314_0_gram2_right := by decide +kernel

private def box30314_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram2_left.bind (run row30314Orientation.signs 32 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4ba948294b194819453b1a2918291b2514251312042b9b4985498219853a782b6b29682b598b4b194819496b2a3b1ba51b251b49898b4b19454b8b49886b78795))).map Grid.toRows)
private def box30314_0_gram3_run0 : Option (Grid 12) := box30314_0_gram3_run0Rows.map Grid.ofRows
private theorem box30314_0_gram3_run0_eq : (box30314_0_gram2_left.bind (run row30314Orientation.signs 32 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4ba948294b194819453b1a2918291b2514251312042b9b4985498219853a782b6b29682b598b4b194819496b2a3b1ba51b251b49898b4b19454b8b49886b78795)) = box30314_0_gram3_run0 := by decide +kernel

private def box30314_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram3_run0.bind (run row30314Orientation.signs 15 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4))).map Grid.toRows)
private def box30314_0_gram3_run32 : Option (Grid 12) := box30314_0_gram3_run32Rows.map Grid.ofRows
private theorem box30314_0_gram3_run32_eq : (box30314_0_gram3_run0.bind (run row30314Orientation.signs 15 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4)) = box30314_0_gram3_run32 := by decide +kernel

private theorem box30314_0_gram3_run : box30314_0_gram2_left.bind (run row30314Orientation.signs 47 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4ba948294b194819453b1a2918291b2514251312042b9b4985498219853a782b6b29682b598b4b194819496b2a3b1ba51b251b49898b4b19454b8b49886b78795) = box30314_0_gram3_run32 :=
  run_from_eq row30314Orientation.signs 32 15 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4ba948294b194819453b1a2918291b2514251312042b9b4985498219853a782b6b29682b598b4b194819496b2a3b1ba51b251b49898b4b19454b8b49886b78795 box30314_0_gram3_run0_eq (box30314_0_gram3_run32_eq)

def box30314_0_gram3 : Tree 12 := .close 47 0xa374a3824382a3b142513120321082a992a854982198a2b682b631b598b4ba948294b194819453b1a2918291b2514251312042b9b4985498219853a782b6b29682b598b4b194819496b2a3b1ba51b251b49898b4b19454b8b49886b78795
private theorem box30314_0_gram3_checked : box30314_0_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_0_gram3_run (by decide +kernel)

private def box30314_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram2_right.bind (run row30314Orientation.signs 3 0x54b8b4988295))).map Grid.toRows)
private def box30314_0_gram4_run0 : Option (Grid 12) := box30314_0_gram4_run0Rows.map Grid.ofRows
private theorem box30314_0_gram4_run0_eq : (box30314_0_gram2_right.bind (run row30314Orientation.signs 3 0x54b8b4988295)) = box30314_0_gram4_run0 := by decide +kernel

private theorem box30314_0_gram4_run : box30314_0_gram2_right.bind (run row30314Orientation.signs 3 0x54b8b4988295) = box30314_0_gram4_run0 :=
  box30314_0_gram4_run0_eq

private def box30314_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram4_run0 0 0 9 10 (64902393225976) false).map Grid.toRows)
private def box30314_0_gram4_left : Option (Grid 12) := box30314_0_gram4_leftRows.map Grid.ofRows
private theorem box30314_0_gram4_left_eq : splitChild? row30314Orientation.signs box30314_0_gram4_run0 0 0 9 10 (64902393225976) false = box30314_0_gram4_left := by decide +kernel

private def box30314_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram4_run0 0 0 9 10 (64902393225976) true).map Grid.toRows)
private def box30314_0_gram4_right : Option (Grid 12) := box30314_0_gram4_rightRows.map Grid.ofRows
private theorem box30314_0_gram4_right_eq : splitChild? row30314Orientation.signs box30314_0_gram4_run0 0 0 9 10 (64902393225976) true = box30314_0_gram4_right := by decide +kernel

private def box30314_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4))).map Grid.toRows)
private def box30314_0_gram5_run0 : Option (Grid 12) := box30314_0_gram5_run0Rows.map Grid.ofRows
private theorem box30314_0_gram5_run0_eq : (box30314_0_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4)) = box30314_0_gram5_run0 := by decide +kernel

private theorem box30314_0_gram5_run : box30314_0_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4) = box30314_0_gram5_run0 :=
  box30314_0_gram5_run0_eq

def box30314_0_gram5 : Tree 12 := .close 2 0xa19591a4
private theorem box30314_0_gram5_checked : box30314_0_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_0_gram5_run (by decide +kernel)

private def box30314_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram4_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a6a29186a9))).map Grid.toRows)
private def box30314_0_gram6_run0 : Option (Grid 12) := box30314_0_gram6_run0Rows.map Grid.ofRows
private theorem box30314_0_gram6_run0_eq : (box30314_0_gram4_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a6a29186a9)) = box30314_0_gram6_run0 := by decide +kernel

private theorem box30314_0_gram6_run : box30314_0_gram4_right.bind (run row30314Orientation.signs 7 0x42b9b29696a464b882a6a29186a9) = box30314_0_gram6_run0 :=
  box30314_0_gram6_run0_eq

private def box30314_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram6_run0 0 0 8 9 (85065168438236) false).map Grid.toRows)
private def box30314_0_gram6_left : Option (Grid 12) := box30314_0_gram6_leftRows.map Grid.ofRows
private theorem box30314_0_gram6_left_eq : splitChild? row30314Orientation.signs box30314_0_gram6_run0 0 0 8 9 (85065168438236) false = box30314_0_gram6_left := by decide +kernel

private def box30314_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram6_run0 0 0 8 9 (85065168438236) true).map Grid.toRows)
private def box30314_0_gram6_right : Option (Grid 12) := box30314_0_gram6_rightRows.map Grid.ofRows
private theorem box30314_0_gram6_right_eq : splitChild? row30314Orientation.signs box30314_0_gram6_run0 0 0 8 9 (85065168438236) true = box30314_0_gram6_right := by decide +kernel

private def box30314_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram6_left.bind (run row30314Orientation.signs 28 0x3120321032983198219893a782b6b29491848152a3b14251312032104298219882b6b2948294b19482914251312054b8ba98b49821988194))).map Grid.toRows)
private def box30314_0_gram7_run0 : Option (Grid 12) := box30314_0_gram7_run0Rows.map Grid.ofRows
private theorem box30314_0_gram7_run0_eq : (box30314_0_gram6_left.bind (run row30314Orientation.signs 28 0x3120321032983198219893a782b6b29491848152a3b14251312032104298219882b6b2948294b19482914251312054b8ba98b49821988194)) = box30314_0_gram7_run0 := by decide +kernel

private theorem box30314_0_gram7_run : box30314_0_gram6_left.bind (run row30314Orientation.signs 28 0x3120321032983198219893a782b6b29491848152a3b14251312032104298219882b6b2948294b19482914251312054b8ba98b49821988194) = box30314_0_gram7_run0 :=
  box30314_0_gram7_run0_eq

def box30314_0_gram7 : Tree 12 := .close 28 0x3120321032983198219893a782b6b29491848152a3b14251312032104298219882b6b2948294b19482914251312054b8ba98b49821988194
private theorem box30314_0_gram7_checked : box30314_0_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30314_0_gram7_run (by decide +kernel)

private def box30314_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram6_right.bind (run row30314Orientation.signs 12 0x82b6b296b2858294425142b986a996b8b498549821988194))).map Grid.toRows)
private def box30314_0_gram8_run0 : Option (Grid 12) := box30314_0_gram8_run0Rows.map Grid.ofRows
private theorem box30314_0_gram8_run0_eq : (box30314_0_gram6_right.bind (run row30314Orientation.signs 12 0x82b6b296b2858294425142b986a996b8b498549821988194)) = box30314_0_gram8_run0 := by decide +kernel

private theorem box30314_0_gram8_run : box30314_0_gram6_right.bind (run row30314Orientation.signs 12 0x82b6b296b2858294425142b986a996b8b498549821988194) = box30314_0_gram8_run0 :=
  box30314_0_gram8_run0_eq

def box30314_0_gram8 : Tree 12 := .close 12 0x82b6b296b2858294425142b986a996b8b498549821988194
private theorem box30314_0_gram8_checked : box30314_0_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_0_gram8_run (by decide +kernel)

def box30314_0_gram6 : Tree 12 := .split 7 0x42b9b29696a464b882a6a29186a9 8 9 (85065168438236) box30314_0_gram7 box30314_0_gram8
private theorem box30314_0_gram6_checked : box30314_0_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_0_gram6_run box30314_0_gram6_left_eq box30314_0_gram6_right_eq box30314_0_gram7_checked box30314_0_gram8_checked

def box30314_0_gram4 : Tree 12 := .split 3 0x54b8b4988295 9 10 (64902393225976) box30314_0_gram5 box30314_0_gram6
private theorem box30314_0_gram4_checked : box30314_0_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_0_gram4_run box30314_0_gram4_left_eq box30314_0_gram4_right_eq box30314_0_gram5_checked box30314_0_gram6_checked

def box30314_0_gram2 : Tree 12 := .split 6 0x312075a921a991a5a19591a4 8 9 (61246738316794) box30314_0_gram3 box30314_0_gram4
private theorem box30314_0_gram2_checked : box30314_0_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_0_gram2_run box30314_0_gram2_left_eq box30314_0_gram2_right_eq box30314_0_gram3_checked box30314_0_gram4_checked

private def box30314_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram1_right.bind (run row30314Orientation.signs 7 0xb296a29696a464b886a9a39791a4))).map Grid.toRows)
private def box30314_0_gram9_run0 : Option (Grid 12) := box30314_0_gram9_run0Rows.map Grid.ofRows
private theorem box30314_0_gram9_run0_eq : (box30314_0_gram1_right.bind (run row30314Orientation.signs 7 0xb296a29696a464b886a9a39791a4)) = box30314_0_gram9_run0 := by decide +kernel

private theorem box30314_0_gram9_run : box30314_0_gram1_right.bind (run row30314Orientation.signs 7 0xb296a29696a464b886a9a39791a4) = box30314_0_gram9_run0 :=
  box30314_0_gram9_run0_eq

private def box30314_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram9_run0 0 0 8 9 (61246738316794) false).map Grid.toRows)
private def box30314_0_gram9_left : Option (Grid 12) := box30314_0_gram9_leftRows.map Grid.ofRows
private theorem box30314_0_gram9_left_eq : splitChild? row30314Orientation.signs box30314_0_gram9_run0 0 0 8 9 (61246738316794) false = box30314_0_gram9_left := by decide +kernel

private def box30314_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram9_run0 0 0 8 9 (61246738316794) true).map Grid.toRows)
private def box30314_0_gram9_right : Option (Grid 12) := box30314_0_gram9_rightRows.map Grid.ofRows
private theorem box30314_0_gram9_right_eq : splitChild? row30314Orientation.signs box30314_0_gram9_run0 0 0 8 9 (61246738316794) true = box30314_0_gram9_right := by decide +kernel

private def box30314_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram9_left.bind (run row30314Orientation.signs 29 0xb653639253626532321031ba65b863a86398539893a753a7a985b1a421b3321031ba21ba86a963a8ba98a39898b475a4b1a4ba94b19454b8b498))).map Grid.toRows)
private def box30314_0_gram10_run0 : Option (Grid 12) := box30314_0_gram10_run0Rows.map Grid.ofRows
private theorem box30314_0_gram10_run0_eq : (box30314_0_gram9_left.bind (run row30314Orientation.signs 29 0xb653639253626532321031ba65b863a86398539893a753a7a985b1a421b3321031ba21ba86a963a8ba98a39898b475a4b1a4ba94b19454b8b498)) = box30314_0_gram10_run0 := by decide +kernel

private theorem box30314_0_gram10_run : box30314_0_gram9_left.bind (run row30314Orientation.signs 29 0xb653639253626532321031ba65b863a86398539893a753a7a985b1a421b3321031ba21ba86a963a8ba98a39898b475a4b1a4ba94b19454b8b498) = box30314_0_gram10_run0 :=
  box30314_0_gram10_run0_eq

def box30314_0_gram10 : Tree 12 := .close 29 0xb653639253626532321031ba65b863a86398539893a753a7a985b1a421b3321031ba21ba86a963a8ba98a39898b475a4b1a4ba94b19454b8b498
private theorem box30314_0_gram10_checked : box30314_0_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box30314_0_gram10_run (by decide +kernel)

private def box30314_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram9_right.bind (run row30314Orientation.signs 27 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98a3988295a9858194))).map Grid.toRows)
private def box30314_0_gram11_run0 : Option (Grid 12) := box30314_0_gram11_run0Rows.map Grid.ofRows
private theorem box30314_0_gram11_run0_eq : (box30314_0_gram9_right.bind (run row30314Orientation.signs 27 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98a3988295a9858194)) = box30314_0_gram11_run0 := by decide +kernel

private theorem box30314_0_gram11_run : box30314_0_gram9_right.bind (run row30314Orientation.signs 27 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98a3988295a9858194) = box30314_0_gram11_run0 :=
  box30314_0_gram11_run0_eq

def box30314_0_gram11 : Tree 12 := .close 27 0x7064706363926052405150212130321021988296329696a431ba65b864b863a893a782a6b1a4b19486a954b8ba98a3988295a9858194
private theorem box30314_0_gram11_checked : box30314_0_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box30314_0_gram11_run (by decide +kernel)

def box30314_0_gram9 : Tree 12 := .split 7 0xb296a29696a464b886a9a39791a4 8 9 (61246738316794) box30314_0_gram10 box30314_0_gram11
private theorem box30314_0_gram9_checked : box30314_0_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_0_gram9_run box30314_0_gram9_left_eq box30314_0_gram9_right_eq box30314_0_gram10_checked box30314_0_gram11_checked

def box30314_0_gram1 : Tree 12 := .split 1 0xb498 9 10 (111320701832466) box30314_0_gram2 box30314_0_gram9
private theorem box30314_0_gram1_checked : box30314_0_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_0_gram1_run box30314_0_gram1_left_eq box30314_0_gram1_right_eq box30314_0_gram2_checked box30314_0_gram9_checked

private def box30314_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram0_right.bind (run row30314Orientation.signs 9 0x71a47195759891a58795a2958295a9859184))).map Grid.toRows)
private def box30314_0_gram12_run0 : Option (Grid 12) := box30314_0_gram12_run0Rows.map Grid.ofRows
private theorem box30314_0_gram12_run0_eq : (box30314_0_gram0_right.bind (run row30314Orientation.signs 9 0x71a47195759891a58795a2958295a9859184)) = box30314_0_gram12_run0 := by decide +kernel

private theorem box30314_0_gram12_run : box30314_0_gram0_right.bind (run row30314Orientation.signs 9 0x71a47195759891a58795a2958295a9859184) = box30314_0_gram12_run0 :=
  box30314_0_gram12_run0_eq

private def box30314_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram12_run0 0 0 9 10 (80017490614092) false).map Grid.toRows)
private def box30314_0_gram12_left : Option (Grid 12) := box30314_0_gram12_leftRows.map Grid.ofRows
private theorem box30314_0_gram12_left_eq : splitChild? row30314Orientation.signs box30314_0_gram12_run0 0 0 9 10 (80017490614092) false = box30314_0_gram12_left := by decide +kernel

private def box30314_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_0_gram12_run0 0 0 9 10 (80017490614092) true).map Grid.toRows)
private def box30314_0_gram12_right : Option (Grid 12) := box30314_0_gram12_rightRows.map Grid.ofRows
private theorem box30314_0_gram12_right_eq : splitChild? row30314Orientation.signs box30314_0_gram12_run0 0 0 9 10 (80017490614092) true = box30314_0_gram12_right := by decide +kernel

private def box30314_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram12_left.bind (run row30314Orientation.signs 14 0x817686b561a57195819465a2a25121a961a791a571a5a295a19591a4))).map Grid.toRows)
private def box30314_0_gram13_run0 : Option (Grid 12) := box30314_0_gram13_run0Rows.map Grid.ofRows
private theorem box30314_0_gram13_run0_eq : (box30314_0_gram12_left.bind (run row30314Orientation.signs 14 0x817686b561a57195819465a2a25121a961a791a571a5a295a19591a4)) = box30314_0_gram13_run0 := by decide +kernel

private theorem box30314_0_gram13_run : box30314_0_gram12_left.bind (run row30314Orientation.signs 14 0x817686b561a57195819465a2a25121a961a791a571a5a295a19591a4) = box30314_0_gram13_run0 :=
  box30314_0_gram13_run0_eq

def box30314_0_gram13 : Tree 12 := .close 14 0x817686b561a57195819465a2a25121a961a791a571a5a295a19591a4
private theorem box30314_0_gram13_checked : box30314_0_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box30314_0_gram13_run (by decide +kernel)

private def box30314_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_0_gram12_right.bind (run row30314Orientation.signs 20 0x932121303120218782b67296329696b38793b293321063a831a8219893a782a6819486a9a39898a4))).map Grid.toRows)
private def box30314_0_gram14_run0 : Option (Grid 12) := box30314_0_gram14_run0Rows.map Grid.ofRows
private theorem box30314_0_gram14_run0_eq : (box30314_0_gram12_right.bind (run row30314Orientation.signs 20 0x932121303120218782b67296329696b38793b293321063a831a8219893a782a6819486a9a39898a4)) = box30314_0_gram14_run0 := by decide +kernel

private theorem box30314_0_gram14_run : box30314_0_gram12_right.bind (run row30314Orientation.signs 20 0x932121303120218782b67296329696b38793b293321063a831a8219893a782a6819486a9a39898a4) = box30314_0_gram14_run0 :=
  box30314_0_gram14_run0_eq

def box30314_0_gram14 : Tree 12 := .close 20 0x932121303120218782b67296329696b38793b293321063a831a8219893a782a6819486a9a39898a4
private theorem box30314_0_gram14_checked : box30314_0_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box30314_0_gram14_run (by decide +kernel)

def box30314_0_gram12 : Tree 12 := .split 9 0x71a47195759891a58795a2958295a9859184 9 10 (80017490614092) box30314_0_gram13 box30314_0_gram14
private theorem box30314_0_gram12_checked : box30314_0_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_0_gram12_run box30314_0_gram12_left_eq box30314_0_gram12_right_eq box30314_0_gram13_checked box30314_0_gram14_checked

def box30314_0_gram0 : Tree 12 := .split 2 0xb296b185 8 9 (108883598559678) box30314_0_gram1 box30314_0_gram12
private theorem box30314_0_gram0_checked : box30314_0_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_0_start = true :=
  Tree.checkToFrom_split_eq box30314_0_gram0_run box30314_0_gram0_left_eq box30314_0_gram0_right_eq box30314_0_gram1_checked box30314_0_gram12_checked

def box30314_0 : CoherenceTree 12 := .box box30314_0_gram0

theorem box30314_0_checked : box30314_0.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30314_0_gram0)
    box30314_0_start_eq box30314_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
