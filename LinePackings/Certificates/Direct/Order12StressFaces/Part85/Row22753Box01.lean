module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22753 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22753_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22753Pattern row22753Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box22753_1_start : Option (Grid 12) := box22753_1_startRows.map Grid.ofRows
private theorem box22753_1_start_eq : (some (angleStart row22753Pattern row22753Cuts (205265626766245, 206743370393976))) = box22753_1_start := by decide +kernel

private def box22753_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_start.bind (run row22753Orientation.signs 6 0x21303210a395b06243902160))).map Grid.toRows)
private def box22753_1_gram0_run0 : Option (Grid 12) := box22753_1_gram0_run0Rows.map Grid.ofRows
private theorem box22753_1_gram0_run0_eq : (box22753_1_start.bind (run row22753Orientation.signs 6 0x21303210a395b06243902160)) = box22753_1_gram0_run0 := by decide +kernel

private theorem box22753_1_gram0_run : box22753_1_start.bind (run row22753Orientation.signs 6 0x21303210a395b06243902160) = box22753_1_gram0_run0 :=
  box22753_1_gram0_run0_eq

private def box22753_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram0_run0 0 0 1 2 (83111683615492) false).map Grid.toRows)
private def box22753_1_gram0_left : Option (Grid 12) := box22753_1_gram0_leftRows.map Grid.ofRows
private theorem box22753_1_gram0_left_eq : splitChild? row22753Orientation.signs box22753_1_gram0_run0 0 0 1 2 (83111683615492) false = box22753_1_gram0_left := by decide +kernel

private def box22753_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram0_run0 0 0 1 2 (83111683615492) true).map Grid.toRows)
private def box22753_1_gram0_right : Option (Grid 12) := box22753_1_gram0_rightRows.map Grid.ofRows
private theorem box22753_1_gram0_right_eq : splitChild? row22753Orientation.signs box22753_1_gram0_run0 0 0 1 2 (83111683615492) true = box22753_1_gram0_right := by decide +kernel

private def box22753_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram0_left.bind (run row22753Orientation.signs 22 0x806186b1b061a3b2b132b3213210b164b1a2b0a2a05164902160b1a5a095a1526052b5328671502161203210))).map Grid.toRows)
private def box22753_1_gram1_run0 : Option (Grid 12) := box22753_1_gram1_run0Rows.map Grid.ofRows
private theorem box22753_1_gram1_run0_eq : (box22753_1_gram0_left.bind (run row22753Orientation.signs 22 0x806186b1b061a3b2b132b3213210b164b1a2b0a2a05164902160b1a5a095a1526052b5328671502161203210)) = box22753_1_gram1_run0 := by decide +kernel

private theorem box22753_1_gram1_run : box22753_1_gram0_left.bind (run row22753Orientation.signs 22 0x806186b1b061a3b2b132b3213210b164b1a2b0a2a05164902160b1a5a095a1526052b5328671502161203210) = box22753_1_gram1_run0 :=
  box22753_1_gram1_run0_eq

private def box22753_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram1_run0 0 0 1 2 (64886010115040) false).map Grid.toRows)
private def box22753_1_gram1_left : Option (Grid 12) := box22753_1_gram1_leftRows.map Grid.ofRows
private theorem box22753_1_gram1_left_eq : splitChild? row22753Orientation.signs box22753_1_gram1_run0 0 0 1 2 (64886010115040) false = box22753_1_gram1_left := by decide +kernel

private def box22753_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram1_run0 0 0 1 2 (64886010115040) true).map Grid.toRows)
private def box22753_1_gram1_right : Option (Grid 12) := box22753_1_gram1_rightRows.map Grid.ofRows
private theorem box22753_1_gram1_right_eq : splitChild? row22753Orientation.signs box22753_1_gram1_run0 0 0 1 2 (64886010115040) true = box22753_1_gram1_right := by decide +kernel

private def box22753_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram1_left.bind (run row22753Orientation.signs 13 0xb1767164b182b132b78176818271b761b2618261325176216120))).map Grid.toRows)
private def box22753_1_gram2_run0 : Option (Grid 12) := box22753_1_gram2_run0Rows.map Grid.ofRows
private theorem box22753_1_gram2_run0_eq : (box22753_1_gram1_left.bind (run row22753Orientation.signs 13 0xb1767164b182b132b78176818271b761b2618261325176216120)) = box22753_1_gram2_run0 := by decide +kernel

private theorem box22753_1_gram2_run : box22753_1_gram1_left.bind (run row22753Orientation.signs 13 0xb1767164b182b132b78176818271b761b2618261325176216120) = box22753_1_gram2_run0 :=
  box22753_1_gram2_run0_eq

def box22753_1_gram2 : Tree 12 := .close 13 0xb1767164b182b132b78176818271b761b2618261325176216120
private theorem box22753_1_gram2_checked : box22753_1_gram2.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22753_1_gram2_run (by decide +kernel)

private def box22753_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram1_right.bind (run row22753Orientation.signs 32 0x21656174716471b2b1a2b18276b1b7818271b761b261b18771867164b1a286b17681b761b26182616490b187a1b2b1a286b1b761b2614061b160b083b3a2b1a261526052b132a1327621a32150213210))).map Grid.toRows)
private def box22753_1_gram3_run0 : Option (Grid 12) := box22753_1_gram3_run0Rows.map Grid.ofRows
private theorem box22753_1_gram3_run0_eq : (box22753_1_gram1_right.bind (run row22753Orientation.signs 32 0x21656174716471b2b1a2b18276b1b7818271b761b261b18771867164b1a286b17681b761b26182616490b187a1b2b1a286b1b761b2614061b160b083b3a2b1a261526052b132a1327621a32150213210)) = box22753_1_gram3_run0 := by decide +kernel

private def box22753_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram3_run0.bind (run row22753Orientation.signs 8 0x21656174716471b2b1a2b18276b1b781))).map Grid.toRows)
private def box22753_1_gram3_run32 : Option (Grid 12) := box22753_1_gram3_run32Rows.map Grid.ofRows
private theorem box22753_1_gram3_run32_eq : (box22753_1_gram3_run0.bind (run row22753Orientation.signs 8 0x21656174716471b2b1a2b18276b1b781)) = box22753_1_gram3_run32 := by decide +kernel

private theorem box22753_1_gram3_run : box22753_1_gram1_right.bind (run row22753Orientation.signs 40 0x21656174716471b2b1a2b18276b1b7818271b761b261b18771867164b1a286b17681b761b26182616490b187a1b2b1a286b1b761b2614061b160b083b3a2b1a261526052b132a1327621a32150213210) = box22753_1_gram3_run32 :=
  run_from_eq row22753Orientation.signs 32 8 0x21656174716471b2b1a2b18276b1b7818271b761b261b18771867164b1a286b17681b761b26182616490b187a1b2b1a286b1b761b2614061b160b083b3a2b1a261526052b132a1327621a32150213210 box22753_1_gram3_run0_eq (box22753_1_gram3_run32_eq)

def box22753_1_gram3 : Tree 12 := .close 40 0x21656174716471b2b1a2b18276b1b7818271b761b261b18771867164b1a286b17681b761b26182616490b187a1b2b1a286b1b761b2614061b160b083b3a2b1a261526052b132a1327621a32150213210
private theorem box22753_1_gram3_checked : box22753_1_gram3.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box22753_1_gram3_run (by decide +kernel)

def box22753_1_gram1 : Tree 12 := .split 22 0x806186b1b061a3b2b132b3213210b164b1a2b0a2a05164902160b1a5a095a1526052b5328671502161203210 1 2 (64886010115040) box22753_1_gram2 box22753_1_gram3
private theorem box22753_1_gram1_checked : box22753_1_gram1.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22753_1_gram1_run box22753_1_gram1_left_eq box22753_1_gram1_right_eq box22753_1_gram2_checked box22753_1_gram3_checked

private def box22753_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram0_right.bind (run row22753Orientation.signs 25 0x86b1b061b1328671b3213210b164b1a2a132a3416490b1a5a3b26152b532a1324361a34121303210a3b26352a15221303210))).map Grid.toRows)
private def box22753_1_gram4_run0 : Option (Grid 12) := box22753_1_gram4_run0Rows.map Grid.ofRows
private theorem box22753_1_gram4_run0_eq : (box22753_1_gram0_right.bind (run row22753Orientation.signs 25 0x86b1b061b1328671b3213210b164b1a2a132a3416490b1a5a3b26152b532a1324361a34121303210a3b26352a15221303210)) = box22753_1_gram4_run0 := by decide +kernel

private theorem box22753_1_gram4_run : box22753_1_gram0_right.bind (run row22753Orientation.signs 25 0x86b1b061b1328671b3213210b164b1a2a132a3416490b1a5a3b26152b532a1324361a34121303210a3b26352a15221303210) = box22753_1_gram4_run0 :=
  box22753_1_gram4_run0_eq

private def box22753_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram4_run0 0 0 1 2 (94685015125522) false).map Grid.toRows)
private def box22753_1_gram4_left : Option (Grid 12) := box22753_1_gram4_leftRows.map Grid.ofRows
private theorem box22753_1_gram4_left_eq : splitChild? row22753Orientation.signs box22753_1_gram4_run0 0 0 1 2 (94685015125522) false = box22753_1_gram4_left := by decide +kernel

private def box22753_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_1_gram4_run0 0 0 1 2 (94685015125522) true).map Grid.toRows)
private def box22753_1_gram4_right : Option (Grid 12) := box22753_1_gram4_rightRows.map Grid.ofRows
private theorem box22753_1_gram4_right_eq : splitChild? row22753Orientation.signs box22753_1_gram4_run0 0 0 1 2 (94685015125522) true = box22753_1_gram4_right := by decide +kernel

private def box22753_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram4_left.bind (run row22753Orientation.signs 32 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132813286b176b1b781b26182614061a621862176216490b16071a4b083a3b2b3a2b1a261526052a732a13281328261806140618231a32173215321602150213210))).map Grid.toRows)
private def box22753_1_gram5_run0 : Option (Grid 12) := box22753_1_gram5_run0Rows.map Grid.ofRows
private theorem box22753_1_gram5_run0_eq : (box22753_1_gram4_left.bind (run row22753Orientation.signs 32 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132813286b176b1b781b26182614061a621862176216490b16071a4b083a3b2b3a2b1a261526052a732a13281328261806140618231a32173215321602150213210)) = box22753_1_gram5_run0 := by decide +kernel

private def box22753_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram5_run0.bind (run row22753Orientation.signs 32 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132))).map Grid.toRows)
private def box22753_1_gram5_run32 : Option (Grid 12) := box22753_1_gram5_run32Rows.map Grid.ofRows
private theorem box22753_1_gram5_run32_eq : (box22753_1_gram5_run0.bind (run row22753Orientation.signs 32 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132)) = box22753_1_gram5_run32 := by decide +kernel

private def box22753_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram5_run32.bind (run row22753Orientation.signs 22 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b186))).map Grid.toRows)
private def box22753_1_gram5_run64 : Option (Grid 12) := box22753_1_gram5_run64Rows.map Grid.ofRows
private theorem box22753_1_gram5_run64_eq : (box22753_1_gram5_run32.bind (run row22753Orientation.signs 22 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b186)) = box22753_1_gram5_run64 := by decide +kernel

private theorem box22753_1_gram5_run : box22753_1_gram4_left.bind (run row22753Orientation.signs 86 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132813286b176b1b781b26182614061a621862176216490b16071a4b083a3b2b3a2b1a261526052a732a13281328261806140618231a32173215321602150213210) = box22753_1_gram5_run64 :=
  run_from_eq row22753Orientation.signs 32 54 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132813286b176b1b781b26182614061a621862176216490b16071a4b083a3b2b3a2b1a261526052a732a13281328261806140618231a32173215321602150213210 box22753_1_gram5_run0_eq (run_from_eq row22753Orientation.signs 32 22 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132 box22753_1_gram5_run32_eq (box22753_1_gram5_run64_eq))

def box22753_1_gram5 : Tree 12 := .close 86 0x8174816484b2b4a2716286b176b142b1b781b2818271b7618461b261826176216421b4a07120b4874287b1867086847671647064b083a253a3b2a0b2b1a27082813286b176b1b781b281b7618461b26182618061a05186217621b3216490a1b6b1867164a253a3b2b1a2a132813286b176b1b781b26182614061a621862176216490b16071a4b083a3b2b3a2b1a261526052a732a13281328261806140618231a32173215321602150213210
private theorem box22753_1_gram5_checked : box22753_1_gram5.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box22753_1_gram5_run (by decide +kernel)

private def box22753_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_1_gram4_right.bind (run row22753Orientation.signs 27 0x8162813286b182618231816021303210813286b18261b16021303210b083b3a2b1a261526052a132813282618061a321502121303210))).map Grid.toRows)
private def box22753_1_gram6_run0 : Option (Grid 12) := box22753_1_gram6_run0Rows.map Grid.ofRows
private theorem box22753_1_gram6_run0_eq : (box22753_1_gram4_right.bind (run row22753Orientation.signs 27 0x8162813286b182618231816021303210813286b18261b16021303210b083b3a2b1a261526052a132813282618061a321502121303210)) = box22753_1_gram6_run0 := by decide +kernel

private theorem box22753_1_gram6_run : box22753_1_gram4_right.bind (run row22753Orientation.signs 27 0x8162813286b182618231816021303210813286b18261b16021303210b083b3a2b1a261526052a132813282618061a321502121303210) = box22753_1_gram6_run0 :=
  box22753_1_gram6_run0_eq

def box22753_1_gram6 : Tree 12 := .close 27 0x8162813286b182618231816021303210813286b18261b16021303210b083b3a2b1a261526052a132813282618061a321502121303210
private theorem box22753_1_gram6_checked : box22753_1_gram6.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box22753_1_gram6_run (by decide +kernel)

def box22753_1_gram4 : Tree 12 := .split 25 0x86b1b061b1328671b3213210b164b1a2a132a3416490b1a5a3b26152b532a1324361a34121303210a3b26352a15221303210 1 2 (94685015125522) box22753_1_gram5 box22753_1_gram6
private theorem box22753_1_gram4_checked : box22753_1_gram4.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22753_1_gram4_run box22753_1_gram4_left_eq box22753_1_gram4_right_eq box22753_1_gram5_checked box22753_1_gram6_checked

def box22753_1_gram0 : Tree 12 := .split 6 0x21303210a395b06243902160 1 2 (83111683615492) box22753_1_gram1 box22753_1_gram4
private theorem box22753_1_gram0_checked : box22753_1_gram0.checkToFrom row22753Orientation.signs (fun _ => false) box22753_1_start = true :=
  Tree.checkToFrom_split_eq box22753_1_gram0_run box22753_1_gram0_left_eq box22753_1_gram0_right_eq box22753_1_gram1_checked box22753_1_gram4_checked

def box22753_1 : CoherenceTree 12 := .box box22753_1_gram0

theorem box22753_1_checked : box22753_1.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22753Pattern) (s := row22753Orientation.signs) (cuts := row22753Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box22753_1_gram0)
    box22753_1_start_eq box22753_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
