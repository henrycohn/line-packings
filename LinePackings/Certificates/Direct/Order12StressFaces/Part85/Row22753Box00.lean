module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22753 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22753_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22753Pattern row22753Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22753_0_start : Option (Grid 12) := box22753_0_startRows.map Grid.ofRows
private theorem box22753_0_start_eq : (some (angleStart row22753Pattern row22753Cuts (203787883138514, 205265626766245))) = box22753_0_start := by decide +kernel

private def box22753_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_0_start.bind (run row22753Orientation.signs 6 0x21303210a395b16464902160))).map Grid.toRows)
private def box22753_0_gram0_run0 : Option (Grid 12) := box22753_0_gram0_run0Rows.map Grid.ofRows
private theorem box22753_0_gram0_run0_eq : (box22753_0_start.bind (run row22753Orientation.signs 6 0x21303210a395b16464902160)) = box22753_0_gram0_run0 := by decide +kernel

private theorem box22753_0_gram0_run : box22753_0_start.bind (run row22753Orientation.signs 6 0x21303210a395b16464902160) = box22753_0_gram0_run0 :=
  box22753_0_gram0_run0_eq

private def box22753_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_0_gram0_run0 0 0 1 2 (79910344607975) false).map Grid.toRows)
private def box22753_0_gram0_left : Option (Grid 12) := box22753_0_gram0_leftRows.map Grid.ofRows
private theorem box22753_0_gram0_left_eq : splitChild? row22753Orientation.signs box22753_0_gram0_run0 0 0 1 2 (79910344607975) false = box22753_0_gram0_left := by decide +kernel

private def box22753_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_0_gram0_run0 0 0 1 2 (79910344607975) true).map Grid.toRows)
private def box22753_0_gram0_right : Option (Grid 12) := box22753_0_gram0_rightRows.map Grid.ofRows
private theorem box22753_0_gram0_right_eq : splitChild? row22753Orientation.signs box22753_0_gram0_run0 0 0 1 2 (79910344607975) true = box22753_0_gram0_right := by decide +kernel

private def box22753_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_0_gram0_left.bind (run row22753Orientation.signs 23 0xb18781b6b176b13286b1b781b761862176213210b132b321b1a22160b1a5a1526052b53286718271502161203210))).map Grid.toRows)
private def box22753_0_gram1_run0 : Option (Grid 12) := box22753_0_gram1_run0Rows.map Grid.ofRows
private theorem box22753_0_gram1_run0_eq : (box22753_0_gram0_left.bind (run row22753Orientation.signs 23 0xb18781b6b176b13286b1b781b761862176213210b132b321b1a22160b1a5a1526052b53286718271502161203210)) = box22753_0_gram1_run0 := by decide +kernel

private theorem box22753_0_gram1_run : box22753_0_gram0_left.bind (run row22753Orientation.signs 23 0xb18781b6b176b13286b1b781b761862176213210b132b321b1a22160b1a5a1526052b53286718271502161203210) = box22753_0_gram1_run0 :=
  box22753_0_gram1_run0_eq

def box22753_0_gram1 : Tree 12 := .close 23 0xb18781b6b176b13286b1b781b761862176213210b132b321b1a22160b1a5a1526052b53286718271502161203210
private theorem box22753_0_gram1_checked : box22753_0_gram1.checkToFrom row22753Orientation.signs (fun _ => false) box22753_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22753_0_gram1_run (by decide +kernel)

private def box22753_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_0_gram0_right.bind (run row22753Orientation.signs 32 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2b06261526052b132a132b321a3218021502121303210b1a2a132a3418231a3b2a152436140617621b32121303210b1a56352a1526152b5328032827121303210))).map Grid.toRows)
private def box22753_0_gram2_run0 : Option (Grid 12) := box22753_0_gram2_run0Rows.map Grid.ofRows
private theorem box22753_0_gram2_run0_eq : (box22753_0_gram0_right.bind (run row22753Orientation.signs 32 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2b06261526052b132a132b321a3218021502121303210b1a2a132a3418231a3b2a152436140617621b32121303210b1a56352a1526152b5328032827121303210)) = box22753_0_gram2_run0 := by decide +kernel

private def box22753_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_0_gram2_run0.bind (run row22753Orientation.signs 24 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2))).map Grid.toRows)
private def box22753_0_gram2_run32 : Option (Grid 12) := box22753_0_gram2_run32Rows.map Grid.ofRows
private theorem box22753_0_gram2_run32_eq : (box22753_0_gram2_run0.bind (run row22753Orientation.signs 24 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2)) = box22753_0_gram2_run32 := by decide +kernel

private theorem box22753_0_gram2_run : box22753_0_gram0_right.bind (run row22753Orientation.signs 56 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2b06261526052b132a132b321a3218021502121303210b1a2a132a3418231a3b2a152436140617621b32121303210b1a56352a1526152b5328032827121303210) = box22753_0_gram2_run32 :=
  run_from_eq row22753Orientation.signs 32 24 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2b06261526052b132a132b321a3218021502121303210b1a2a132a3418231a3b2a152436140617621b32121303210b1a56352a1526152b5328032827121303210 box22753_0_gram2_run0_eq (box22753_0_gram2_run32_eq)

def box22753_0_gram2 : Tree 12 := .close 56 0x42bab487b2874287b76184618261823176217164a253a3b2813286b176b182b1b781b4616490b160b120b083b3a2b1a2b06261526052b132a132b321a3218021502121303210b1a2a132a3418231a3b2a152436140617621b32121303210b1a56352a1526152b5328032827121303210
private theorem box22753_0_gram2_checked : box22753_0_gram2.checkToFrom row22753Orientation.signs (fun _ => false) box22753_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box22753_0_gram2_run (by decide +kernel)

def box22753_0_gram0 : Tree 12 := .split 6 0x21303210a395b16464902160 1 2 (79910344607975) box22753_0_gram1 box22753_0_gram2
private theorem box22753_0_gram0_checked : box22753_0_gram0.checkToFrom row22753Orientation.signs (fun _ => false) box22753_0_start = true :=
  Tree.checkToFrom_split_eq box22753_0_gram0_run box22753_0_gram0_left_eq box22753_0_gram0_right_eq box22753_0_gram1_checked box22753_0_gram2_checked

def box22753_0 : CoherenceTree 12 := .box box22753_0_gram0

theorem box22753_0_checked : box22753_0.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22753Pattern) (s := row22753Orientation.signs) (cuts := row22753Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22753_0_gram0)
    box22753_0_start_eq box22753_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
