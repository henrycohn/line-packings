module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26070_2_start : Option (Grid 12) := box26070_2_startRows.map Grid.ofRows
private theorem box26070_2_start_eq : (some (angleStart row26070Pattern row26070Cuts (204896190859312, 205265626766245))) = box26070_2_start := by decide +kernel

private def box26070_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_start.bind (run row26070Orientation.signs 20 0x40813271213032103271984021303210327121303210a19450733271954154314380823021303210))).map Grid.toRows)
private def box26070_2_gram0_run0 : Option (Grid 12) := box26070_2_gram0_run0Rows.map Grid.ofRows
private theorem box26070_2_gram0_run0_eq : (box26070_2_start.bind (run row26070Orientation.signs 20 0x40813271213032103271984021303210327121303210a19450733271954154314380823021303210)) = box26070_2_gram0_run0 := by decide +kernel

private theorem box26070_2_gram0_run : box26070_2_start.bind (run row26070Orientation.signs 20 0x40813271213032103271984021303210327121303210a19450733271954154314380823021303210) = box26070_2_gram0_run0 :=
  box26070_2_gram0_run0_eq

private def box26070_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram0_run0 0 0 1 10 (94723799903912) false).map Grid.toRows)
private def box26070_2_gram0_left : Option (Grid 12) := box26070_2_gram0_leftRows.map Grid.ofRows
private theorem box26070_2_gram0_left_eq : splitChild? row26070Orientation.signs box26070_2_gram0_run0 0 0 1 10 (94723799903912) false = box26070_2_gram0_left := by decide +kernel

private def box26070_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram0_run0 0 0 1 10 (94723799903912) true).map Grid.toRows)
private def box26070_2_gram0_right : Option (Grid 12) := box26070_2_gram0_rightRows.map Grid.ofRows
private theorem box26070_2_gram0_right_eq : splitChild? row26070Orientation.signs box26070_2_gram0_run0 0 0 1 10 (94723799903912) true = box26070_2_gram0_right := by decide +kernel

private def box26070_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram0_left.bind (run row26070Orientation.signs 12 0x80a7a097a987a09470939783a0839083807387a1a971a041))).map Grid.toRows)
private def box26070_2_gram1_run0 : Option (Grid 12) := box26070_2_gram1_run0Rows.map Grid.ofRows
private theorem box26070_2_gram1_run0_eq : (box26070_2_gram0_left.bind (run row26070Orientation.signs 12 0x80a7a097a987a09470939783a0839083807387a1a971a041)) = box26070_2_gram1_run0 := by decide +kernel

private theorem box26070_2_gram1_run : box26070_2_gram0_left.bind (run row26070Orientation.signs 12 0x80a7a097a987a09470939783a0839083807387a1a971a041) = box26070_2_gram1_run0 :=
  box26070_2_gram1_run0_eq

def box26070_2_gram1 : Tree 12 := .close 12 0x80a7a097a987a09470939783a0839083807387a1a971a041
private theorem box26070_2_gram1_checked : box26070_2_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box26070_2_gram1_run (by decide +kernel)

private def box26070_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram0_right.bind (run row26070Orientation.signs 24 0x213032109783327198402130321040813271213032108193b2713271984021303210b7a8b1a591a4ba81327121303210))).map Grid.toRows)
private def box26070_2_gram2_run0 : Option (Grid 12) := box26070_2_gram2_run0Rows.map Grid.ofRows
private theorem box26070_2_gram2_run0_eq : (box26070_2_gram0_right.bind (run row26070Orientation.signs 24 0x213032109783327198402130321040813271213032108193b2713271984021303210b7a8b1a591a4ba81327121303210)) = box26070_2_gram2_run0 := by decide +kernel

private theorem box26070_2_gram2_run : box26070_2_gram0_right.bind (run row26070Orientation.signs 24 0x213032109783327198402130321040813271213032108193b2713271984021303210b7a8b1a591a4ba81327121303210) = box26070_2_gram2_run0 :=
  box26070_2_gram2_run0_eq

private def box26070_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram2_run0 0 0 3 10 (-93256815327164) false).map Grid.toRows)
private def box26070_2_gram2_left : Option (Grid 12) := box26070_2_gram2_leftRows.map Grid.ofRows
private theorem box26070_2_gram2_left_eq : splitChild? row26070Orientation.signs box26070_2_gram2_run0 0 0 3 10 (-93256815327164) false = box26070_2_gram2_left := by decide +kernel

private def box26070_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram2_run0 0 0 3 10 (-93256815327164) true).map Grid.toRows)
private def box26070_2_gram2_right : Option (Grid 12) := box26070_2_gram2_rightRows.map Grid.ofRows
private theorem box26070_2_gram2_right_eq : splitChild? row26070Orientation.signs box26070_2_gram2_run0 0 0 3 10 (-93256815327164) true = box26070_2_gram2_right := by decide +kernel

private def box26070_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram2_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a29792b6b296b975b175b781b281b721a940b296b975b175b721b296b9758193a073b721b296a395b97595a3b721b296b97195719271b72191a3a093b781b2818271))).map Grid.toRows)
private def box26070_2_gram3_run0 : Option (Grid 12) := box26070_2_gram3_run0Rows.map Grid.ofRows
private theorem box26070_2_gram3_run0_eq : (box26070_2_gram2_left.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a29792b6b296b975b175b781b281b721a940b296b975b175b721b296b9758193a073b721b296a395b97595a3b721b296b97195719271b72191a3a093b781b2818271)) = box26070_2_gram3_run0 := by decide +kernel

private def box26070_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram3_run0.bind (run row26070Orientation.signs 15 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a297))).map Grid.toRows)
private def box26070_2_gram3_run32 : Option (Grid 12) := box26070_2_gram3_run32Rows.map Grid.ofRows
private theorem box26070_2_gram3_run32_eq : (box26070_2_gram3_run0.bind (run row26070Orientation.signs 15 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a297)) = box26070_2_gram3_run32 := by decide +kernel

private theorem box26070_2_gram3_run : box26070_2_gram2_left.bind (run row26070Orientation.signs 47 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a29792b6b296b975b175b781b281b721a940b296b975b175b721b296b9758193a073b721b296a395b97595a3b721b296b97195719271b72191a3a093b781b2818271) = box26070_2_gram3_run32 :=
  run_from_eq row26070Orientation.signs 32 15 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a29792b6b296b975b175b781b281b721a940b296b975b175b721b296b9758193a073b721b296a395b97595a3b721b296b97195719271b72191a3a093b781b2818271 box26070_2_gram3_run0_eq (box26070_2_gram3_run32_eq)

def box26070_2_gram3 : Tree 12 := .close 47 0x21b882a7a29792b6b296b975b175b962b781b281b72192a082a0a290a29792b6b296b975b175b781b281b721a940b296b975b175b721b296b9758193a073b721b296a395b97595a3b721b296b97195719271b72191a3a093b781b2818271
private theorem box26070_2_gram3_checked : box26070_2_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box26070_2_gram3_run (by decide +kernel)

private def box26070_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram2_right.bind (run row26070Orientation.signs 12 0xb7818193978398404081b7218193b281827187a3a0839571))).map Grid.toRows)
private def box26070_2_gram4_run0 : Option (Grid 12) := box26070_2_gram4_run0Rows.map Grid.ofRows
private theorem box26070_2_gram4_run0_eq : (box26070_2_gram2_right.bind (run row26070Orientation.signs 12 0xb7818193978398404081b7218193b281827187a3a0839571)) = box26070_2_gram4_run0 := by decide +kernel

private theorem box26070_2_gram4_run : box26070_2_gram2_right.bind (run row26070Orientation.signs 12 0xb7818193978398404081b7218193b281827187a3a0839571) = box26070_2_gram4_run0 :=
  box26070_2_gram4_run0_eq

private def box26070_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram4_run0 0 0 1 10 (133671567277547) false).map Grid.toRows)
private def box26070_2_gram4_left : Option (Grid 12) := box26070_2_gram4_leftRows.map Grid.ofRows
private theorem box26070_2_gram4_left_eq : splitChild? row26070Orientation.signs box26070_2_gram4_run0 0 0 1 10 (133671567277547) false = box26070_2_gram4_left := by decide +kernel

private def box26070_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_2_gram4_run0 0 0 1 10 (133671567277547) true).map Grid.toRows)
private def box26070_2_gram4_right : Option (Grid 12) := box26070_2_gram4_rightRows.map Grid.ofRows
private theorem box26070_2_gram4_right_eq : splitChild? row26070Orientation.signs box26070_2_gram4_run0 0 0 1 10 (133671567277547) true = box26070_2_gram4_right := by decide +kernel

private def box26070_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram4_left.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b97581937093978391739571927140519541b721a9409840a0975097b29697839173b281b971927182714051a9409840a09750978193709397834051a940984050974051954154a1a051))).map Grid.toRows)
private def box26070_2_gram5_run0 : Option (Grid 12) := box26070_2_gram5_run0Rows.map Grid.ofRows
private theorem box26070_2_gram5_run0_eq : (box26070_2_gram4_left.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b97581937093978391739571927140519541b721a9409840a0975097b29697839173b281b971927182714051a9409840a09750978193709397834051a940984050974051954154a1a051)) = box26070_2_gram5_run0 := by decide +kernel

private def box26070_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram5_run0.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b9758193709397839173))).map Grid.toRows)
private def box26070_2_gram5_run32 : Option (Grid 12) := box26070_2_gram5_run32Rows.map Grid.ofRows
private theorem box26070_2_gram5_run32_eq : (box26070_2_gram5_run0.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b9758193709397839173)) = box26070_2_gram5_run32 := by decide +kernel

private def box26070_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram5_run32.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193))).map Grid.toRows)
private def box26070_2_gram5_run64 : Option (Grid 12) := box26070_2_gram5_run64Rows.map Grid.ofRows
private theorem box26070_2_gram5_run64_eq : (box26070_2_gram5_run32.bind (run row26070Orientation.signs 32 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193)) = box26070_2_gram5_run64 := by decide +kernel

private def box26070_2_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram5_run64.bind (run row26070Orientation.signs 15 0x21b882a7a297219792b6b296b975b175819397839172b962b781b2819271))).map Grid.toRows)
private def box26070_2_gram5_run96 : Option (Grid 12) := box26070_2_gram5_run96Rows.map Grid.ofRows
private theorem box26070_2_gram5_run96_eq : (box26070_2_gram5_run64.bind (run row26070Orientation.signs 15 0x21b882a7a297219792b6b296b975b175819397839172b962b781b2819271)) = box26070_2_gram5_run96 := by decide +kernel

private theorem box26070_2_gram5_run : box26070_2_gram4_left.bind (run row26070Orientation.signs 111 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b97581937093978391739571927140519541b721a9409840a0975097b29697839173b281b971927182714051a9409840a09750978193709397834051a940984050974051954154a1a051) = box26070_2_gram5_run96 :=
  run_from_eq row26070Orientation.signs 32 79 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b97581937093978391739571927140519541b721a9409840a0975097b29697839173b281b971927182714051a9409840a09750978193709397834051a940984050974051954154a1a051 box26070_2_gram5_run0_eq (run_from_eq row26070Orientation.signs 32 47 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b9758193709397839173 box26070_2_gram5_run32_eq (run_from_eq row26070Orientation.signs 32 15 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193 box26070_2_gram5_run64_eq (box26070_2_gram5_run96_eq)))

def box26070_2_gram5 : Tree 12 := .close 111 0x21b882a7a297219792b6b296b975b175819397839172b962b781b281927182719541b721a2902180a9409840a09792b6b296b975b17581939783917382b1b781b28195719271827140519541b721a9409840a0975097b296b975b1758193978391739571927140519541b721a9409840a0975097b296b97597839173b28195719271827140519541b721a9409840a0975097b296b97581937093978391739571927140519541b721a9409840a0975097b29697839173b281b971927182714051a9409840a09750978193709397834051a940984050974051954154a1a051
private theorem box26070_2_gram5_checked : box26070_2_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box26070_2_gram5_run (by decide +kernel)

private def box26070_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_2_gram4_right.bind (run row26070Orientation.signs 6 0xb296b281b9719271b1a591a4))).map Grid.toRows)
private def box26070_2_gram6_run0 : Option (Grid 12) := box26070_2_gram6_run0Rows.map Grid.ofRows
private theorem box26070_2_gram6_run0_eq : (box26070_2_gram4_right.bind (run row26070Orientation.signs 6 0xb296b281b9719271b1a591a4)) = box26070_2_gram6_run0 := by decide +kernel

private theorem box26070_2_gram6_run : box26070_2_gram4_right.bind (run row26070Orientation.signs 6 0xb296b281b9719271b1a591a4) = box26070_2_gram6_run0 :=
  box26070_2_gram6_run0_eq

def box26070_2_gram6 : Tree 12 := .close 6 0xb296b281b9719271b1a591a4
private theorem box26070_2_gram6_checked : box26070_2_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box26070_2_gram6_run (by decide +kernel)

def box26070_2_gram4 : Tree 12 := .split 12 0xb7818193978398404081b7218193b281827187a3a0839571 1 10 (133671567277547) box26070_2_gram5 box26070_2_gram6
private theorem box26070_2_gram4_checked : box26070_2_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26070_2_gram4_run box26070_2_gram4_left_eq box26070_2_gram4_right_eq box26070_2_gram5_checked box26070_2_gram6_checked

def box26070_2_gram2 : Tree 12 := .split 24 0x213032109783327198402130321040813271213032108193b2713271984021303210b7a8b1a591a4ba81327121303210 3 10 (-93256815327164) box26070_2_gram3 box26070_2_gram4
private theorem box26070_2_gram2_checked : box26070_2_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_2_gram2_run box26070_2_gram2_left_eq box26070_2_gram2_right_eq box26070_2_gram3_checked box26070_2_gram4_checked

def box26070_2_gram0 : Tree 12 := .split 20 0x40813271213032103271984021303210327121303210a19450733271954154314380823021303210 1 10 (94723799903912) box26070_2_gram1 box26070_2_gram2
private theorem box26070_2_gram0_checked : box26070_2_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_2_start = true :=
  Tree.checkToFrom_split_eq box26070_2_gram0_run box26070_2_gram0_left_eq box26070_2_gram0_right_eq box26070_2_gram1_checked box26070_2_gram2_checked

def box26070_2 : CoherenceTree 12 := .box box26070_2_gram0

theorem box26070_2_checked : box26070_2.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26070_2_gram0)
    box26070_2_start_eq box26070_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
