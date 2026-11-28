module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram667_left.bind (run row27686Orientation.signs 10 0x92303210217395413210217354712130321075a1))).map Grid.toRows)
private def box27686_3_gram668_run0 : Option (Grid 12) := box27686_3_gram668_run0Rows.map Grid.ofRows
private theorem box27686_3_gram668_run0_eq : (box27686_3_gram667_left.bind (run row27686Orientation.signs 10 0x92303210217395413210217354712130321075a1)) = box27686_3_gram668_run0 := by decide +kernel

private theorem box27686_3_gram668_run : box27686_3_gram667_left.bind (run row27686Orientation.signs 10 0x92303210217395413210217354712130321075a1) = box27686_3_gram668_run0 :=
  box27686_3_gram668_run0_eq

private def box27686_3_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram668_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram668_left : Option (Grid 12) := box27686_3_gram668_leftRows.map Grid.ofRows
private theorem box27686_3_gram668_left_eq : splitChild? row27686Orientation.signs box27686_3_gram668_run0 0 0 1 10 (133535555458154) false = box27686_3_gram668_left := by decide +kernel

private def box27686_3_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram668_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram668_right : Option (Grid 12) := box27686_3_gram668_rightRows.map Grid.ofRows
private theorem box27686_3_gram668_right_eq : splitChild? row27686Orientation.signs box27686_3_gram668_run0 0 0 1 10 (133535555458154) true = box27686_3_gram668_right := by decide +kernel

private def box27686_3_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram668_left.bind (run row27686Orientation.signs 6 0x4375a974975375a154a1a471))).map Grid.toRows)
private def box27686_3_gram669_run0 : Option (Grid 12) := box27686_3_gram669_run0Rows.map Grid.ofRows
private theorem box27686_3_gram669_run0_eq : (box27686_3_gram668_left.bind (run row27686Orientation.signs 6 0x4375a974975375a154a1a471)) = box27686_3_gram669_run0 := by decide +kernel

private theorem box27686_3_gram669_run : box27686_3_gram668_left.bind (run row27686Orientation.signs 6 0x4375a974975375a154a1a471) = box27686_3_gram669_run0 :=
  box27686_3_gram669_run0_eq

private def box27686_3_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram669_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram669_left : Option (Grid 12) := box27686_3_gram669_leftRows.map Grid.ofRows
private theorem box27686_3_gram669_left_eq : splitChild? row27686Orientation.signs box27686_3_gram669_run0 0 0 3 7 (47006963527554) false = box27686_3_gram669_left := by decide +kernel

private def box27686_3_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram669_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram669_right : Option (Grid 12) := box27686_3_gram669_rightRows.map Grid.ofRows
private theorem box27686_3_gram669_right_eq : splitChild? row27686Orientation.signs box27686_3_gram669_run0 0 0 3 7 (47006963527554) true = box27686_3_gram669_right := by decide +kernel

private def box27686_3_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram669_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62121303210a27321732130321021737653635221303210527321736152403121306320321087a3527321736072a371537143717031))).map Grid.toRows)
private def box27686_3_gram670_run0 : Option (Grid 12) := box27686_3_gram670_run0Rows.map Grid.ofRows
private theorem box27686_3_gram670_run0_eq : (box27686_3_gram669_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62121303210a27321732130321021737653635221303210527321736152403121306320321087a3527321736072a371537143717031)) = box27686_3_gram670_run0 := by decide +kernel

private def box27686_3_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram670_run0.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_3_gram670_run32 : Option (Grid 12) := box27686_3_gram670_run32Rows.map Grid.ofRows
private theorem box27686_3_gram670_run32_eq : (box27686_3_gram670_run0.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_3_gram670_run32 := by decide +kernel

private theorem box27686_3_gram670_run : box27686_3_gram669_left.bind (run row27686Orientation.signs 34 0x61a5a62161a5a62161a5a62161a5a62121303210a27321732130321021737653635221303210527321736152403121306320321087a3527321736072a371537143717031) = box27686_3_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a62161a5a62161a5a62161a5a62121303210a27321732130321021737653635221303210527321736152403121306320321087a3527321736072a371537143717031 box27686_3_gram670_run0_eq (box27686_3_gram670_run32_eq)

private def box27686_3_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram670_run32 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram670_left : Option (Grid 12) := box27686_3_gram670_leftRows.map Grid.ofRows
private theorem box27686_3_gram670_left_eq : splitChild? row27686Orientation.signs box27686_3_gram670_run32 0 0 1 7 (-50712489381561) false = box27686_3_gram670_left := by decide +kernel

private def box27686_3_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram670_run32 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram670_right : Option (Grid 12) := box27686_3_gram670_rightRows.map Grid.ofRows
private theorem box27686_3_gram670_right_eq : splitChild? row27686Orientation.signs box27686_3_gram670_run32 0 0 1 7 (-50712489381561) true = box27686_3_gram670_right := by decide +kernel

private def box27686_3_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram670_left.bind (run row27686Orientation.signs 22 0x90a898b68073987196718671974197317621a94061a587a32173a0739143a072a471a37143717031a6213210))).map Grid.toRows)
private def box27686_3_gram671_run0 : Option (Grid 12) := box27686_3_gram671_run0Rows.map Grid.ofRows
private theorem box27686_3_gram671_run0_eq : (box27686_3_gram670_left.bind (run row27686Orientation.signs 22 0x90a898b68073987196718671974197317621a94061a587a32173a0739143a072a471a37143717031a6213210)) = box27686_3_gram671_run0 := by decide +kernel

private theorem box27686_3_gram671_run : box27686_3_gram670_left.bind (run row27686Orientation.signs 22 0x90a898b68073987196718671974197317621a94061a587a32173a0739143a072a471a37143717031a6213210) = box27686_3_gram671_run0 :=
  box27686_3_gram671_run0_eq

def box27686_3_gram671 : Tree 12 := .close 22 0x90a898b68073987196718671974197317621a94061a587a32173a0739143a072a471a37143717031a6213210
private theorem box27686_3_gram671_checked : box27686_3_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram671_run (by decide +kernel)

private def box27686_3_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram670_right.bind (run row27686Orientation.signs 28 0x409884a798b687a38073a38287329871967186718261973140318621762121303210617587a3a27382732173914387a175a1a37143717621))).map Grid.toRows)
private def box27686_3_gram672_run0 : Option (Grid 12) := box27686_3_gram672_run0Rows.map Grid.ofRows
private theorem box27686_3_gram672_run0_eq : (box27686_3_gram670_right.bind (run row27686Orientation.signs 28 0x409884a798b687a38073a38287329871967186718261973140318621762121303210617587a3a27382732173914387a175a1a37143717621)) = box27686_3_gram672_run0 := by decide +kernel

private theorem box27686_3_gram672_run : box27686_3_gram670_right.bind (run row27686Orientation.signs 28 0x409884a798b687a38073a38287329871967186718261973140318621762121303210617587a3a27382732173914387a175a1a37143717621) = box27686_3_gram672_run0 :=
  box27686_3_gram672_run0_eq

def box27686_3_gram672 : Tree 12 := .close 28 0x409884a798b687a38073a38287329871967186718261973140318621762121303210617587a3a27382732173914387a175a1a37143717621
private theorem box27686_3_gram672_checked : box27686_3_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram672_run (by decide +kernel)

def box27686_3_gram670 : Tree 12 := .split 34 0x61a5a62161a5a62161a5a62161a5a62121303210a27321732130321021737653635221303210527321736152403121306320321087a3527321736072a371537143717031 1 7 (-50712489381561) box27686_3_gram671 box27686_3_gram672
private theorem box27686_3_gram670_checked : box27686_3_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram669_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram670_run box27686_3_gram670_left_eq box27686_3_gram670_right_eq box27686_3_gram671_checked box27686_3_gram672_checked

private def box27686_3_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram669_right.bind (run row27686Orientation.signs 5 0x63722130321021732130))).map Grid.toRows)
private def box27686_3_gram673_run0 : Option (Grid 12) := box27686_3_gram673_run0Rows.map Grid.ofRows
private theorem box27686_3_gram673_run0_eq : (box27686_3_gram669_right.bind (run row27686Orientation.signs 5 0x63722130321021732130)) = box27686_3_gram673_run0 := by decide +kernel

private theorem box27686_3_gram673_run : box27686_3_gram669_right.bind (run row27686Orientation.signs 5 0x63722130321021732130) = box27686_3_gram673_run0 :=
  box27686_3_gram673_run0_eq

private def box27686_3_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram673_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram673_left : Option (Grid 12) := box27686_3_gram673_leftRows.map Grid.ofRows
private theorem box27686_3_gram673_left_eq : splitChild? row27686Orientation.signs box27686_3_gram673_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram673_left := by decide +kernel

private def box27686_3_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram673_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram673_right : Option (Grid 12) := box27686_3_gram673_rightRows.map Grid.ofRows
private theorem box27686_3_gram673_right_eq : splitChild? row27686Orientation.signs box27686_3_gram673_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram673_right := by decide +kernel

private def box27686_3_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram673_left.bind (run row27686Orientation.signs 32 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073a65376536352857184718741903184a0914032108493a983527321738073637298715471537197314031327087a3a0737653914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram674_run0 : Option (Grid 12) := box27686_3_gram674_run0Rows.map Grid.ofRows
private theorem box27686_3_gram674_run0_eq : (box27686_3_gram673_left.bind (run row27686Orientation.signs 32 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073a65376536352857184718741903184a0914032108493a983527321738073637298715471537197314031327087a3a0737653914375a1a471a371537143717031)) = box27686_3_gram674_run0 := by decide +kernel

private def box27686_3_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram674_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073))).map Grid.toRows)
private def box27686_3_gram674_run32 : Option (Grid 12) := box27686_3_gram674_run32Rows.map Grid.ofRows
private theorem box27686_3_gram674_run32_eq : (box27686_3_gram674_run0.bind (run row27686Orientation.signs 32 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073)) = box27686_3_gram674_run32 := by decide +kernel

private def box27686_3_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram674_run32.bind (run row27686Orientation.signs 1 0x7196))).map Grid.toRows)
private def box27686_3_gram674_run64 : Option (Grid 12) := box27686_3_gram674_run64Rows.map Grid.ofRows
private theorem box27686_3_gram674_run64_eq : (box27686_3_gram674_run32.bind (run row27686Orientation.signs 1 0x7196)) = box27686_3_gram674_run64 := by decide +kernel

private theorem box27686_3_gram674_run : box27686_3_gram673_left.bind (run row27686Orientation.signs 65 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073a65376536352857184718741903184a0914032108493a983527321738073637298715471537197314031327087a3a0737653914375a1a471a371537143717031) = box27686_3_gram674_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073a65376536352857184718741903184a0914032108493a983527321738073637298715471537197314031327087a3a0737653914375a1a471a371537143717031 box27686_3_gram674_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073 box27686_3_gram674_run32_eq (box27686_3_gram674_run64_eq))

def box27686_3_gram674 : Tree 12 := .close 65 0x719696a561a5a68595749174a6939783857376929562635287a19671321063b996b8b39861a592a3819397839741a6218621a940984061a5a2738273817321738073a65376536352857184718741903184a0914032108493a983527321738073637298715471537197314031327087a3a0737653914375a1a471a371537143717031
private theorem box27686_3_gram674_checked : box27686_3_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram674_run (by decide +kernel)

private def box27686_3_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram673_right.bind (run row27686Orientation.signs 32 0x409898b6967186717621984091402130321096b861a59783a621862184a098402130321061a584938473a2738273817321738073a653765363529871537197314031321087a352732173a0739143a07287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram675_run0 : Option (Grid 12) := box27686_3_gram675_run0Rows.map Grid.ofRows
private theorem box27686_3_gram675_run0_eq : (box27686_3_gram673_right.bind (run row27686Orientation.signs 32 0x409898b6967186717621984091402130321096b861a59783a621862184a098402130321061a584938473a2738273817321738073a653765363529871537197314031321087a352732173a0739143a07287a175a1a471a371537143717031)) = box27686_3_gram675_run0 := by decide +kernel

private def box27686_3_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram675_run0.bind (run row27686Orientation.signs 15 0x409898b6967186717621984091402130321096b861a59783a621862184a0))).map Grid.toRows)
private def box27686_3_gram675_run32 : Option (Grid 12) := box27686_3_gram675_run32Rows.map Grid.ofRows
private theorem box27686_3_gram675_run32_eq : (box27686_3_gram675_run0.bind (run row27686Orientation.signs 15 0x409898b6967186717621984091402130321096b861a59783a621862184a0)) = box27686_3_gram675_run32 := by decide +kernel

private theorem box27686_3_gram675_run : box27686_3_gram673_right.bind (run row27686Orientation.signs 47 0x409898b6967186717621984091402130321096b861a59783a621862184a098402130321061a584938473a2738273817321738073a653765363529871537197314031321087a352732173a0739143a07287a175a1a471a371537143717031) = box27686_3_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b6967186717621984091402130321096b861a59783a621862184a098402130321061a584938473a2738273817321738073a653765363529871537197314031321087a352732173a0739143a07287a175a1a471a371537143717031 box27686_3_gram675_run0_eq (box27686_3_gram675_run32_eq)

def box27686_3_gram675 : Tree 12 := .close 47 0x409898b6967186717621984091402130321096b861a59783a621862184a098402130321061a584938473a2738273817321738073a653765363529871537197314031321087a352732173a0739143a07287a175a1a471a371537143717031
private theorem box27686_3_gram675_checked : box27686_3_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram675_run (by decide +kernel)

def box27686_3_gram673 : Tree 12 := .split 5 0x63722130321021732130 1 7 (-50712489381561) box27686_3_gram674 box27686_3_gram675
private theorem box27686_3_gram673_checked : box27686_3_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram673_run box27686_3_gram673_left_eq box27686_3_gram673_right_eq box27686_3_gram674_checked box27686_3_gram675_checked

def box27686_3_gram669 : Tree 12 := .split 6 0x4375a974975375a154a1a471 3 7 (47006963527554) box27686_3_gram670 box27686_3_gram673
private theorem box27686_3_gram669_checked : box27686_3_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram668_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram669_run box27686_3_gram669_left_eq box27686_3_gram669_right_eq box27686_3_gram670_checked box27686_3_gram673_checked

private def box27686_3_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram668_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a941))).map Grid.toRows)
private def box27686_3_gram676_run0 : Option (Grid 12) := box27686_3_gram676_run0Rows.map Grid.ofRows
private theorem box27686_3_gram676_run0_eq : (box27686_3_gram668_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a941)) = box27686_3_gram676_run0 := by decide +kernel

private theorem box27686_3_gram676_run : box27686_3_gram668_right.bind (run row27686Orientation.signs 4 0x43a7a471a351a941) = box27686_3_gram676_run0 :=
  box27686_3_gram676_run0_eq

private def box27686_3_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram676_run0 0 0 3 7 (47006963527554) false).map Grid.toRows)
private def box27686_3_gram676_left : Option (Grid 12) := box27686_3_gram676_leftRows.map Grid.ofRows
private theorem box27686_3_gram676_left_eq : splitChild? row27686Orientation.signs box27686_3_gram676_run0 0 0 3 7 (47006963527554) false = box27686_3_gram676_left := by decide +kernel

private def box27686_3_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram676_run0 0 0 3 7 (47006963527554) true).map Grid.toRows)
private def box27686_3_gram676_right : Option (Grid 12) := box27686_3_gram676_rightRows.map Grid.ofRows
private theorem box27686_3_gram676_right_eq : splitChild? row27686Orientation.signs box27686_3_gram676_run0 0 0 3 7 (47006963527554) true = box27686_3_gram676_right := by decide +kernel

private def box27686_3_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram676_left.bind (run row27686Orientation.signs 22 0x2130321061a52173a62121303210a27321732130321061a52173213032102130217376536372a37153714371))).map Grid.toRows)
private def box27686_3_gram677_run0 : Option (Grid 12) := box27686_3_gram677_run0Rows.map Grid.ofRows
private theorem box27686_3_gram677_run0_eq : (box27686_3_gram676_left.bind (run row27686Orientation.signs 22 0x2130321061a52173a62121303210a27321732130321061a52173213032102130217376536372a37153714371)) = box27686_3_gram677_run0 := by decide +kernel

private theorem box27686_3_gram677_run : box27686_3_gram676_left.bind (run row27686Orientation.signs 22 0x2130321061a52173a62121303210a27321732130321061a52173213032102130217376536372a37153714371) = box27686_3_gram677_run0 :=
  box27686_3_gram677_run0_eq

private def box27686_3_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram677_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram677_left : Option (Grid 12) := box27686_3_gram677_leftRows.map Grid.ofRows
private theorem box27686_3_gram677_left_eq : splitChild? row27686Orientation.signs box27686_3_gram677_run0 0 0 1 10 (145367422040525) false = box27686_3_gram677_left := by decide +kernel

private def box27686_3_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram677_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram677_right : Option (Grid 12) := box27686_3_gram677_rightRows.map Grid.ofRows
private theorem box27686_3_gram677_right_eq : splitChild? row27686Orientation.signs box27686_3_gram677_run0 0 0 1 10 (145367422040525) true = box27686_3_gram677_right := by decide +kernel

private def box27686_3_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram677_left.bind (run row27686Orientation.signs 32 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2735073a382826170515031862161a582735371a62161a587a3a27375a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_3_gram678_run0 : Option (Grid 12) := box27686_3_gram678_run0Rows.map Grid.ofRows
private theorem box27686_3_gram678_run0_eq : (box27686_3_gram677_left.bind (run row27686Orientation.signs 32 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2735073a382826170515031862161a582735371a62161a587a3a27375a182a1a471a371a6213210)) = box27686_3_gram678_run0 := by decide +kernel

private def box27686_3_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram678_run0.bind (run row27686Orientation.signs 32 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3))).map Grid.toRows)
private def box27686_3_gram678_run32 : Option (Grid 12) := box27686_3_gram678_run32Rows.map Grid.ofRows
private theorem box27686_3_gram678_run32_eq : (box27686_3_gram678_run0.bind (run row27686Orientation.signs 32 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3)) = box27686_3_gram678_run32 := by decide +kernel

private def box27686_3_gram678_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram678_run32.bind (run row27686Orientation.signs 20 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a273))).map Grid.toRows)
private def box27686_3_gram678_run64 : Option (Grid 12) := box27686_3_gram678_run64Rows.map Grid.ofRows
private theorem box27686_3_gram678_run64_eq : (box27686_3_gram678_run32.bind (run row27686Orientation.signs 20 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a273)) = box27686_3_gram678_run64 := by decide +kernel

private theorem box27686_3_gram678_run : box27686_3_gram677_left.bind (run row27686Orientation.signs 84 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2735073a382826170515031862161a582735371a62161a587a3a27375a182a1a471a371a6213210) = box27686_3_gram678_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2735073a382826170515031862161a582735371a62161a587a3a27375a182a1a471a371a6213210 box27686_3_gram678_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3 box27686_3_gram678_run32_eq (box27686_3_gram678_run64_eq))

private def box27686_3_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram678_run64 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram678_left : Option (Grid 12) := box27686_3_gram678_leftRows.map Grid.ofRows
private theorem box27686_3_gram678_left_eq : splitChild? row27686Orientation.signs box27686_3_gram678_run64 0 0 1 7 (-50712489381561) false = box27686_3_gram678_left := by decide +kernel

private def box27686_3_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram678_run64 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram678_right : Option (Grid 12) := box27686_3_gram678_rightRows.map Grid.ofRows
private theorem box27686_3_gram678_right_eq : splitChild? row27686Orientation.signs box27686_3_gram678_run64 0 0 1 7 (-50712489381561) true = box27686_3_gram678_right := by decide +kernel

private def box27686_3_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram678_left.bind (run row27686Orientation.signs 32 0xa983a38282718261a9409840321086b984a798b661a587a380a38493a2732173a073807398539543a382a07287329671a4715471a3715371437182617051974197317031a621862176219140))).map Grid.toRows)
private def box27686_3_gram679_run0 : Option (Grid 12) := box27686_3_gram679_run0Rows.map Grid.ofRows
private theorem box27686_3_gram679_run0_eq : (box27686_3_gram678_left.bind (run row27686Orientation.signs 32 0xa983a38282718261a9409840321086b984a798b661a587a380a38493a2732173a073807398539543a382a07287329671a4715471a3715371437182617051974197317031a621862176219140)) = box27686_3_gram679_run0 := by decide +kernel

private def box27686_3_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram679_run0.bind (run row27686Orientation.signs 6 0xa983a38282718261a9409840))).map Grid.toRows)
private def box27686_3_gram679_run32 : Option (Grid 12) := box27686_3_gram679_run32Rows.map Grid.ofRows
private theorem box27686_3_gram679_run32_eq : (box27686_3_gram679_run0.bind (run row27686Orientation.signs 6 0xa983a38282718261a9409840)) = box27686_3_gram679_run32 := by decide +kernel

private theorem box27686_3_gram679_run : box27686_3_gram678_left.bind (run row27686Orientation.signs 38 0xa983a38282718261a9409840321086b984a798b661a587a380a38493a2732173a073807398539543a382a07287329671a4715471a3715371437182617051974197317031a621862176219140) = box27686_3_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa983a38282718261a9409840321086b984a798b661a587a380a38493a2732173a073807398539543a382a07287329671a4715471a3715371437182617051974197317031a621862176219140 box27686_3_gram679_run0_eq (box27686_3_gram679_run32_eq)

def box27686_3_gram679 : Tree 12 := .close 38 0xa983a38282718261a9409840321086b984a798b661a587a380a38493a2732173a073807398539543a382a07287329671a4715471a3715371437182617051974197317031a621862176219140
private theorem box27686_3_gram679_checked : box27686_3_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram679_run (by decide +kernel)

private def box27686_3_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram678_right.bind (run row27686Orientation.signs 32 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b162873296718571637182719761826197317621a940984021303210b39884a743a798b661a587a3a2732173a073985395439143a07275a154a1a67196718671a471a3715371437197419731703176219140))).map Grid.toRows)
private def box27686_3_gram680_run0 : Option (Grid 12) := box27686_3_gram680_run0Rows.map Grid.ofRows
private theorem box27686_3_gram680_run0_eq : (box27686_3_gram678_right.bind (run row27686Orientation.signs 32 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b162873296718571637182719761826197317621a940984021303210b39884a743a798b661a587a3a2732173a073985395439143a07275a154a1a67196718671a471a3715371437197419731703176219140)) = box27686_3_gram680_run0 := by decide +kernel

private def box27686_3_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram680_run0.bind (run row27686Orientation.signs 23 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b16287329671857163718271976182619731))).map Grid.toRows)
private def box27686_3_gram680_run32 : Option (Grid 12) := box27686_3_gram680_run32Rows.map Grid.ofRows
private theorem box27686_3_gram680_run32_eq : (box27686_3_gram680_run0.bind (run row27686Orientation.signs 23 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b16287329671857163718271976182619731)) = box27686_3_gram680_run32 := by decide +kernel

private theorem box27686_3_gram680_run : box27686_3_gram678_right.bind (run row27686Orientation.signs 55 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b162873296718571637182719761826197317621a940984021303210b39884a743a798b661a587a3a2732173a073985395439143a07275a154a1a67196718671a471a3715371437197419731703176219140) = box27686_3_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b162873296718571637182719761826197317621a940984021303210b39884a743a798b661a587a3a2732173a073985395439143a07275a154a1a67196718671a471a3715371437197419731703176219140 box27686_3_gram680_run0_eq (box27686_3_gram680_run32_eq)

def box27686_3_gram680 : Tree 12 := .close 55 0x8197918798b681b686a561a587a385a3a693b193857381739143a382b162873296718571637182719761826197317621a940984021303210b39884a743a798b661a587a3a2732173a073985395439143a07275a154a1a67196718671a471a3715371437197419731703176219140
private theorem box27686_3_gram680_checked : box27686_3_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram678_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram680_run (by decide +kernel)

def box27686_3_gram678 : Tree 12 := .split 84 0x61a58573a27382739143a38282614031a62143a761a587a3a2738273a3828261a62161a587a3a2738273a38287328261a62161a587a3a2738273a3828261a62161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2738273a382826161a587a3a2738273a3828261a62161a587a3a2738273a382a62187a3a2735073a382826170515031862161a582735371a62161a587a3a27375a182a1a471a371a6213210 1 7 (-50712489381561) box27686_3_gram679 box27686_3_gram680
private theorem box27686_3_gram678_checked : box27686_3_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram677_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram678_run box27686_3_gram678_left_eq box27686_3_gram678_right_eq box27686_3_gram679_checked box27686_3_gram680_checked

private def box27686_3_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram677_right.bind (run row27686Orientation.signs 26 0x8621a94082618621914061a58573827391435371a6516451a05150414031a62143a761a587a3a27387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_3_gram681_run0 : Option (Grid 12) := box27686_3_gram681_run0Rows.map Grid.ofRows
private theorem box27686_3_gram681_run0_eq : (box27686_3_gram677_right.bind (run row27686Orientation.signs 26 0x8621a94082618621914061a58573827391435371a6516451a05150414031a62143a761a587a3a27387a175a154a1a471a371a621)) = box27686_3_gram681_run0 := by decide +kernel

private theorem box27686_3_gram681_run : box27686_3_gram677_right.bind (run row27686Orientation.signs 26 0x8621a94082618621914061a58573827391435371a6516451a05150414031a62143a761a587a3a27387a175a154a1a471a371a621) = box27686_3_gram681_run0 :=
  box27686_3_gram681_run0_eq

private def box27686_3_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram681_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram681_left : Option (Grid 12) := box27686_3_gram681_leftRows.map Grid.ofRows
private theorem box27686_3_gram681_left_eq : splitChild? row27686Orientation.signs box27686_3_gram681_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram681_left := by decide +kernel

private def box27686_3_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram681_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram681_right : Option (Grid 12) := box27686_3_gram681_rightRows.map Grid.ofRows
private theorem box27686_3_gram681_right_eq : splitChild? row27686Orientation.signs box27686_3_gram681_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram681_right := by decide +kernel

private def box27686_3_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram681_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162873263718261762132a0a940984086b9b39884a743a798b6b29687a392a3a2732173a073807398539543a0729671a4715471a371537143719741973170317621))).map Grid.toRows)
private def box27686_3_gram682_run0 : Option (Grid 12) := box27686_3_gram682_run0Rows.map Grid.ofRows
private theorem box27686_3_gram682_run0_eq : (box27686_3_gram681_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162873263718261762132a0a940984086b9b39884a743a798b6b29687a392a3a2732173a073807398539543a0729671a4715471a371537143719741973170317621)) = box27686_3_gram682_run0 := by decide +kernel

private def box27686_3_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram682_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162))).map Grid.toRows)
private def box27686_3_gram682_run32 : Option (Grid 12) := box27686_3_gram682_run32Rows.map Grid.ofRows
private theorem box27686_3_gram682_run32_eq : (box27686_3_gram682_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162)) = box27686_3_gram682_run32 := by decide +kernel

private theorem box27686_3_gram682_run : box27686_3_gram681_left.bind (run row27686Orientation.signs 45 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162873263718261762132a0a940984086b9b39884a743a798b6b29687a392a3a2732173a073807398539543a0729671a4715471a371537143719741973170317621) = box27686_3_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162873263718261762132a0a940984086b9b39884a743a798b6b29687a392a3a2732173a073807398539543a0729671a4715471a371537143719741973170317621 box27686_3_gram682_run0_eq (box27686_3_gram682_run32_eq)

def box27686_3_gram682 : Tree 12 := .close 45 0x61b8b19898b681b686a561a5a693b193a98385739143a382b162873263718261762132a0a940984086b9b39884a743a798b6b29687a392a3a2732173a073807398539543a0729671a4715471a371537143719741973170317621
private theorem box27686_3_gram682_checked : box27686_3_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram682_run (by decide +kernel)

private def box27686_3_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram681_right.bind (run row27686Orientation.signs 23 0x326563946493527396716471637153719731762132a02130321061a521739143a07275a1a671a371437170317621))).map Grid.toRows)
private def box27686_3_gram683_run0 : Option (Grid 12) := box27686_3_gram683_run0Rows.map Grid.ofRows
private theorem box27686_3_gram683_run0_eq : (box27686_3_gram681_right.bind (run row27686Orientation.signs 23 0x326563946493527396716471637153719731762132a02130321061a521739143a07275a1a671a371437170317621)) = box27686_3_gram683_run0 := by decide +kernel

private theorem box27686_3_gram683_run : box27686_3_gram681_right.bind (run row27686Orientation.signs 23 0x326563946493527396716471637153719731762132a02130321061a521739143a07275a1a671a371437170317621) = box27686_3_gram683_run0 :=
  box27686_3_gram683_run0_eq

def box27686_3_gram683 : Tree 12 := .close 23 0x326563946493527396716471637153719731762132a02130321061a521739143a07275a1a671a371437170317621
private theorem box27686_3_gram683_checked : box27686_3_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram683_run (by decide +kernel)

def box27686_3_gram681 : Tree 12 := .split 26 0x8621a94082618621914061a58573827391435371a6516451a05150414031a62143a761a587a3a27387a175a154a1a471a371a621 1 7 (-50712489381561) box27686_3_gram682 box27686_3_gram683
private theorem box27686_3_gram681_checked : box27686_3_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram681_run box27686_3_gram681_left_eq box27686_3_gram681_right_eq box27686_3_gram682_checked box27686_3_gram683_checked

def box27686_3_gram677 : Tree 12 := .split 22 0x2130321061a52173a62121303210a27321732130321061a52173213032102130217376536372a37153714371 1 10 (145367422040525) box27686_3_gram678 box27686_3_gram681
private theorem box27686_3_gram677_checked : box27686_3_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram676_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram677_run box27686_3_gram677_left_eq box27686_3_gram677_right_eq box27686_3_gram678_checked box27686_3_gram681_checked

private def box27686_3_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram676_right.bind (run row27686Orientation.signs 13 0x21303210217376a221303210a27321732130a072a37143717031))).map Grid.toRows)
private def box27686_3_gram684_run0 : Option (Grid 12) := box27686_3_gram684_run0Rows.map Grid.ofRows
private theorem box27686_3_gram684_run0_eq : (box27686_3_gram676_right.bind (run row27686Orientation.signs 13 0x21303210217376a221303210a27321732130a072a37143717031)) = box27686_3_gram684_run0 := by decide +kernel

private theorem box27686_3_gram684_run : box27686_3_gram676_right.bind (run row27686Orientation.signs 13 0x21303210217376a221303210a27321732130a072a37143717031) = box27686_3_gram684_run0 :=
  box27686_3_gram684_run0_eq

private def box27686_3_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram684_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram684_left : Option (Grid 12) := box27686_3_gram684_leftRows.map Grid.ofRows
private theorem box27686_3_gram684_left_eq : splitChild? row27686Orientation.signs box27686_3_gram684_run0 0 0 1 10 (145367422040525) false = box27686_3_gram684_left := by decide +kernel

private def box27686_3_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram684_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram684_right : Option (Grid 12) := box27686_3_gram684_rightRows.map Grid.ofRows
private theorem box27686_3_gram684_right_eq : splitChild? row27686Orientation.signs box27686_3_gram684_run0 0 0 1 10 (145367422040525) true = box27686_3_gram684_right := by decide +kernel

private def box27686_3_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram684_left.bind (run row27686Orientation.signs 24 0x61a576a2a62161a55031a621a940914061a5a65363525371a0515041403143a7a2735273637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram685_run0 : Option (Grid 12) := box27686_3_gram685_run0Rows.map Grid.ofRows
private theorem box27686_3_gram685_run0_eq : (box27686_3_gram684_left.bind (run row27686Orientation.signs 24 0x61a576a2a62161a55031a621a940914061a5a65363525371a0515041403143a7a2735273637287a175a154a1a471a371)) = box27686_3_gram685_run0 := by decide +kernel

private theorem box27686_3_gram685_run : box27686_3_gram684_left.bind (run row27686Orientation.signs 24 0x61a576a2a62161a55031a621a940914061a5a65363525371a0515041403143a7a2735273637287a175a154a1a471a371) = box27686_3_gram685_run0 :=
  box27686_3_gram685_run0_eq

private def box27686_3_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram685_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram685_left : Option (Grid 12) := box27686_3_gram685_leftRows.map Grid.ofRows
private theorem box27686_3_gram685_left_eq : splitChild? row27686Orientation.signs box27686_3_gram685_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram685_left := by decide +kernel

private def box27686_3_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram685_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram685_right : Option (Grid 12) := box27686_3_gram685_rightRows.map Grid.ofRows
private theorem box27686_3_gram685_right_eq : splitChild? row27686Orientation.signs box27686_3_gram685_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram685_right := by decide +kernel

private def box27686_3_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram685_left.bind (run row27686Orientation.signs 32 0x96b898b69843967186718471974176218490984084a743a7617587a380a384932173a0738073985395439143a07275a18571a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_3_gram686_run0 : Option (Grid 12) := box27686_3_gram686_run0Rows.map Grid.ofRows
private theorem box27686_3_gram686_run0_eq : (box27686_3_gram685_left.bind (run row27686Orientation.signs 32 0x96b898b69843967186718471974176218490984084a743a7617587a380a384932173a0738073985395439143a07275a18571a4715471a3715371437170317621)) = box27686_3_gram686_run0 := by decide +kernel

private theorem box27686_3_gram686_run : box27686_3_gram685_left.bind (run row27686Orientation.signs 32 0x96b898b69843967186718471974176218490984084a743a7617587a380a384932173a0738073985395439143a07275a18571a4715471a3715371437170317621) = box27686_3_gram686_run0 :=
  box27686_3_gram686_run0_eq

def box27686_3_gram686 : Tree 12 := .close 32 0x96b898b69843967186718471974176218490984084a743a7617587a380a384932173a0738073985395439143a07275a18571a4715471a3715371437170317621
private theorem box27686_3_gram686_checked : box27686_3_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram686_run (by decide +kernel)

private def box27686_3_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram685_right.bind (run row27686Orientation.signs 27 0x90a898b68073967186717051973150317621a94021303210617587a390a32173a0739143a07275a1a471a37153714371705170317621))).map Grid.toRows)
private def box27686_3_gram687_run0 : Option (Grid 12) := box27686_3_gram687_run0Rows.map Grid.ofRows
private theorem box27686_3_gram687_run0_eq : (box27686_3_gram685_right.bind (run row27686Orientation.signs 27 0x90a898b68073967186717051973150317621a94021303210617587a390a32173a0739143a07275a1a471a37153714371705170317621)) = box27686_3_gram687_run0 := by decide +kernel

private theorem box27686_3_gram687_run : box27686_3_gram685_right.bind (run row27686Orientation.signs 27 0x90a898b68073967186717051973150317621a94021303210617587a390a32173a0739143a07275a1a471a37153714371705170317621) = box27686_3_gram687_run0 :=
  box27686_3_gram687_run0_eq

def box27686_3_gram687 : Tree 12 := .close 27 0x90a898b68073967186717051973150317621a94021303210617587a390a32173a0739143a07275a1a471a37153714371705170317621
private theorem box27686_3_gram687_checked : box27686_3_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram687_run (by decide +kernel)

def box27686_3_gram685 : Tree 12 := .split 24 0x61a576a2a62161a55031a621a940914061a5a65363525371a0515041403143a7a2735273637287a175a154a1a471a371 1 7 (-50712489381561) box27686_3_gram686 box27686_3_gram687
private theorem box27686_3_gram685_checked : box27686_3_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram685_run box27686_3_gram685_left_eq box27686_3_gram685_right_eq box27686_3_gram686_checked box27686_3_gram687_checked

private def box27686_3_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram684_right.bind (run row27686Orientation.signs 32 0x61a5a621213061a532a0a940a273a051a62132a061a5a2738273507376a2a05170515031a62132a0217350735371a051403143a761a5a67587a3a273507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_3_gram688_run0 : Option (Grid 12) := box27686_3_gram688_run0Rows.map Grid.ofRows
private theorem box27686_3_gram688_run0_eq : (box27686_3_gram684_right.bind (run row27686Orientation.signs 32 0x61a5a621213061a532a0a940a273a051a62132a061a5a2738273507376a2a05170515031a62132a0217350735371a051403143a761a5a67587a3a273507387a175a182a1a471a371)) = box27686_3_gram688_run0 := by decide +kernel

private def box27686_3_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram688_run0.bind (run row27686Orientation.signs 4 0x61a5a621213061a5))).map Grid.toRows)
private def box27686_3_gram688_run32 : Option (Grid 12) := box27686_3_gram688_run32Rows.map Grid.ofRows
private theorem box27686_3_gram688_run32_eq : (box27686_3_gram688_run0.bind (run row27686Orientation.signs 4 0x61a5a621213061a5)) = box27686_3_gram688_run32 := by decide +kernel

private theorem box27686_3_gram688_run : box27686_3_gram684_right.bind (run row27686Orientation.signs 36 0x61a5a621213061a532a0a940a273a051a62132a061a5a2738273507376a2a05170515031a62132a0217350735371a051403143a761a5a67587a3a273507387a175a182a1a471a371) = box27686_3_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a621213061a532a0a940a273a051a62132a061a5a2738273507376a2a05170515031a62132a0217350735371a051403143a761a5a67587a3a273507387a175a182a1a471a371 box27686_3_gram688_run0_eq (box27686_3_gram688_run32_eq)

private def box27686_3_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram688_run32 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram688_left : Option (Grid 12) := box27686_3_gram688_leftRows.map Grid.ofRows
private theorem box27686_3_gram688_left_eq : splitChild? row27686Orientation.signs box27686_3_gram688_run32 0 0 1 7 (-50712489381561) false = box27686_3_gram688_left := by decide +kernel

private def box27686_3_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram688_run32 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram688_right : Option (Grid 12) := box27686_3_gram688_rightRows.map Grid.ofRows
private theorem box27686_3_gram688_right_eq : splitChild? row27686Orientation.signs box27686_3_gram688_run32 0 0 1 7 (-50712489381561) true = box27686_3_gram688_right := by decide +kernel

private def box27686_3_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram688_left.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b998b661a5a273827321739671a0519741a34197315031a6218621762132a0984084a787a3a2732173a07380739143a072a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram689_run0 : Option (Grid 12) := box27686_3_gram689_run0Rows.map Grid.ofRows
private theorem box27686_3_gram689_run0_eq : (box27686_3_gram688_left.bind (run row27686Orientation.signs 32 0xa283a273a382826132a086b998b661a5a273827321739671a0519741a34197315031a6218621762132a0984084a787a3a2732173a07380739143a072a471a371537143717031)) = box27686_3_gram689_run0 := by decide +kernel

private def box27686_3_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram689_run0.bind (run row27686Orientation.signs 3 0xa283a273a382))).map Grid.toRows)
private def box27686_3_gram689_run32 : Option (Grid 12) := box27686_3_gram689_run32Rows.map Grid.ofRows
private theorem box27686_3_gram689_run32_eq : (box27686_3_gram689_run0.bind (run row27686Orientation.signs 3 0xa283a273a382)) = box27686_3_gram689_run32 := by decide +kernel

private theorem box27686_3_gram689_run : box27686_3_gram688_left.bind (run row27686Orientation.signs 35 0xa283a273a382826132a086b998b661a5a273827321739671a0519741a34197315031a6218621762132a0984084a787a3a2732173a07380739143a072a471a371537143717031) = box27686_3_gram689_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa283a273a382826132a086b998b661a5a273827321739671a0519741a34197315031a6218621762132a0984084a787a3a2732173a07380739143a072a471a371537143717031 box27686_3_gram689_run0_eq (box27686_3_gram689_run32_eq)

def box27686_3_gram689 : Tree 12 := .close 35 0xa283a273a382826132a086b998b661a5a273827321739671a0519741a34197315031a6218621762132a0984084a787a3a2732173a07380739143a072a471a371537143717031
private theorem box27686_3_gram689_checked : box27686_3_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram689_run (by decide +kernel)

private def box27686_3_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram688_right.bind (run row27686Orientation.signs 32 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471a651a051974197317621602132a0a940984091402130321084a721a7617587a390a3a273a073807350739143a07287a175a1a471a37153714371705170317621))).map Grid.toRows)
private def box27686_3_gram690_run0 : Option (Grid 12) := box27686_3_gram690_run0Rows.map Grid.ofRows
private theorem box27686_3_gram690_run0_eq : (box27686_3_gram688_right.bind (run row27686Orientation.signs 32 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471a651a051974197317621602132a0a940984091402130321084a721a7617587a390a3a273a073807350739143a07287a175a1a471a37153714371705170317621)) = box27686_3_gram690_run0 := by decide +kernel

private def box27686_3_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram690_run0.bind (run row27686Orientation.signs 18 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471))).map Grid.toRows)
private def box27686_3_gram690_run32 : Option (Grid 12) := box27686_3_gram690_run32Rows.map Grid.ofRows
private theorem box27686_3_gram690_run32_eq : (box27686_3_gram690_run0.bind (run row27686Orientation.signs 18 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471)) = box27686_3_gram690_run32 := by decide +kernel

private theorem box27686_3_gram690_run : box27686_3_gram688_right.bind (run row27686Orientation.signs 50 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471a651a051974197317621602132a0a940984091402130321084a721a7617587a390a3a273a073807350739143a07287a175a1a471a37153714371705170317621) = box27686_3_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471a651a051974197317621602132a0a940984091402130321084a721a7617587a390a3a273a073807350739143a07287a175a1a471a37153714371705170317621 box27686_3_gram690_run0_eq (box27686_3_gram690_run32_eq)

def box27686_3_gram690 : Tree 12 := .close 50 0x73627681634132a0649086b963b9b39898b661a587a390a3a273a372a671967186716471a651a051974197317621602132a0a940984091402130321084a721a7617587a390a3a273a073807350739143a07287a175a1a471a37153714371705170317621
private theorem box27686_3_gram690_checked : box27686_3_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram690_run (by decide +kernel)

def box27686_3_gram688 : Tree 12 := .split 36 0x61a5a621213061a532a0a940a273a051a62132a061a5a2738273507376a2a05170515031a62132a0217350735371a051403143a761a5a67587a3a273507387a175a182a1a471a371 1 7 (-50712489381561) box27686_3_gram689 box27686_3_gram690
private theorem box27686_3_gram688_checked : box27686_3_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram688_run box27686_3_gram688_left_eq box27686_3_gram688_right_eq box27686_3_gram689_checked box27686_3_gram690_checked

def box27686_3_gram684 : Tree 12 := .split 13 0x21303210217376a221303210a27321732130a072a37143717031 1 10 (145367422040525) box27686_3_gram685 box27686_3_gram688
private theorem box27686_3_gram684_checked : box27686_3_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram676_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram684_run box27686_3_gram684_left_eq box27686_3_gram684_right_eq box27686_3_gram685_checked box27686_3_gram688_checked

def box27686_3_gram676 : Tree 12 := .split 4 0x43a7a471a351a941 3 7 (47006963527554) box27686_3_gram677 box27686_3_gram684
private theorem box27686_3_gram676_checked : box27686_3_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram676_run box27686_3_gram676_left_eq box27686_3_gram676_right_eq box27686_3_gram677_checked box27686_3_gram684_checked

def box27686_3_gram668 : Tree 12 := .split 10 0x92303210217395413210217354712130321075a1 1 10 (133535555458154) box27686_3_gram669 box27686_3_gram676
theorem box27686_3_gram668_checked : box27686_3_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram668_run box27686_3_gram668_left_eq box27686_3_gram668_right_eq box27686_3_gram669_checked box27686_3_gram676_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
