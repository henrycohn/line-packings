module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22753 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22753_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22753Pattern row22753Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box22753_2_start : Option (Grid 12) := box22753_2_startRows.map Grid.ofRows
private theorem box22753_2_start_eq : (some (angleStart row22753Pattern row22753Cuts (206743370393976, 207482242207841))) = box22753_2_start := by decide +kernel

private def box22753_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_start.bind (run row22753Orientation.signs 10 0x21303210a395b164b06286716490439021602130))).map Grid.toRows)
private def box22753_2_gram0_run0 : Option (Grid 12) := box22753_2_gram0_run0Rows.map Grid.ofRows
private theorem box22753_2_gram0_run0_eq : (box22753_2_start.bind (run row22753Orientation.signs 10 0x21303210a395b164b06286716490439021602130)) = box22753_2_gram0_run0 := by decide +kernel

private theorem box22753_2_gram0_run : box22753_2_start.bind (run row22753Orientation.signs 10 0x21303210a395b164b06286716490439021602130) = box22753_2_gram0_run0 :=
  box22753_2_gram0_run0_eq

private def box22753_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram0_run0 0 0 1 2 (84597177742624) false).map Grid.toRows)
private def box22753_2_gram0_left : Option (Grid 12) := box22753_2_gram0_leftRows.map Grid.ofRows
private theorem box22753_2_gram0_left_eq : splitChild? row22753Orientation.signs box22753_2_gram0_run0 0 0 1 2 (84597177742624) false = box22753_2_gram0_left := by decide +kernel

private def box22753_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram0_run0 0 0 1 2 (84597177742624) true).map Grid.toRows)
private def box22753_2_gram0_right : Option (Grid 12) := box22753_2_gram0_rightRows.map Grid.ofRows
private theorem box22753_2_gram0_right_eq : splitChild? row22753Orientation.signs box22753_2_gram0_run0 0 0 1 2 (84597177742624) true = box22753_2_gram0_right := by decide +kernel

private def box22753_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram0_left.bind (run row22753Orientation.signs 22 0xb0616490b083b3a2b1a26052a3215021b1324061a341b3212160b1a5a3b2a1526052b5328061502161203210))).map Grid.toRows)
private def box22753_2_gram1_run0 : Option (Grid 12) := box22753_2_gram1_run0Rows.map Grid.ofRows
private theorem box22753_2_gram1_run0_eq : (box22753_2_gram0_left.bind (run row22753Orientation.signs 22 0xb0616490b083b3a2b1a26052a3215021b1324061a341b3212160b1a5a3b2a1526052b5328061502161203210)) = box22753_2_gram1_run0 := by decide +kernel

private theorem box22753_2_gram1_run : box22753_2_gram0_left.bind (run row22753Orientation.signs 22 0xb0616490b083b3a2b1a26052a3215021b1324061a341b3212160b1a5a3b2a1526052b5328061502161203210) = box22753_2_gram1_run0 :=
  box22753_2_gram1_run0_eq

private def box22753_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram1_run0 0 0 1 2 (69718564576199) false).map Grid.toRows)
private def box22753_2_gram1_left : Option (Grid 12) := box22753_2_gram1_leftRows.map Grid.ofRows
private theorem box22753_2_gram1_left_eq : splitChild? row22753Orientation.signs box22753_2_gram1_run0 0 0 1 2 (69718564576199) false = box22753_2_gram1_left := by decide +kernel

private def box22753_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram1_run0 0 0 1 2 (69718564576199) true).map Grid.toRows)
private def box22753_2_gram1_right : Option (Grid 12) := box22753_2_gram1_rightRows.map Grid.ofRows
private theorem box22753_2_gram1_right_eq : splitChild? row22753Orientation.signs box22753_2_gram1_run0 0 0 1 2 (69718564576199) true = box22753_2_gram1_right := by decide +kernel

private def box22753_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram1_left.bind (run row22753Orientation.signs 19 0x86b186717621216081b6b18671867164b1a26052a13286b18671b261325176215021b1606120))).map Grid.toRows)
private def box22753_2_gram2_run0 : Option (Grid 12) := box22753_2_gram2_run0Rows.map Grid.ofRows
private theorem box22753_2_gram2_run0_eq : (box22753_2_gram1_left.bind (run row22753Orientation.signs 19 0x86b186717621216081b6b18671867164b1a26052a13286b18671b261325176215021b1606120)) = box22753_2_gram2_run0 := by decide +kernel

private theorem box22753_2_gram2_run : box22753_2_gram1_left.bind (run row22753Orientation.signs 19 0x86b186717621216081b6b18671867164b1a26052a13286b18671b261325176215021b1606120) = box22753_2_gram2_run0 :=
  box22753_2_gram2_run0_eq

def box22753_2_gram2 : Tree 12 := .close 19 0x86b186717621216081b6b18671867164b1a26052a13286b18671b261325176215021b1606120
private theorem box22753_2_gram2_checked : box22753_2_gram2.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22753_2_gram2_run (by decide +kernel)

private def box22753_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram1_right.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b16073b871a4b0838163a3b2a1b2b3a2b1a2a732a13286b1b781b761b2617621a321b160b083a3b2b3a2b1a2635261526052b132a132a32173216321532150213210))).map Grid.toRows)
private def box22753_2_gram3_run0 : Option (Grid 12) := box22753_2_gram3_run0Rows.map Grid.ofRows
private theorem box22753_2_gram3_run0_eq : (box22753_2_gram1_right.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b16073b871a4b0838163a3b2a1b2b3a2b1a2a732a13286b1b781b761b2617621a321b160b083a3b2b3a2b1a2635261526052b132a132a32173216321532150213210)) = box22753_2_gram3_run0 := by decide +kernel

private def box22753_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram3_run0.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b160))).map Grid.toRows)
private def box22753_2_gram3_run32 : Option (Grid 12) := box22753_2_gram3_run32Rows.map Grid.ofRows
private theorem box22753_2_gram3_run32_eq : (box22753_2_gram3_run0.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b160)) = box22753_2_gram3_run32 := by decide +kernel

private def box22753_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram3_run32.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a265))).map Grid.toRows)
private def box22753_2_gram3_run64 : Option (Grid 12) := box22753_2_gram3_run64Rows.map Grid.ofRows
private theorem box22753_2_gram3_run64_eq : (box22753_2_gram3_run32.bind (run row22753Orientation.signs 32 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a265)) = box22753_2_gram3_run64 := by decide +kernel

private def box22753_2_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram3_run64.bind (run row22753Orientation.signs 9 0x4321431043b840b7b4a7b487428782967086))).map Grid.toRows)
private def box22753_2_gram3_run96 : Option (Grid 12) := box22753_2_gram3_run96Rows.map Grid.ofRows
private theorem box22753_2_gram3_run96_eq : (box22753_2_gram3_run64.bind (run row22753Orientation.signs 9 0x4321431043b840b7b4a7b487428782967086)) = box22753_2_gram3_run96 := by decide +kernel

private theorem box22753_2_gram3_run : box22753_2_gram1_right.bind (run row22753Orientation.signs 105 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b16073b871a4b0838163a3b2a1b2b3a2b1a2a732a13286b1b781b761b2617621a321b160b083a3b2b3a2b1a2635261526052b132a132a32173216321532150213210) = box22753_2_gram3_run96 :=
  run_from_eq row22753Orientation.signs 32 73 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b16073b871a4b0838163a3b2a1b2b3a2b1a2a732a13286b1b781b761b2617621a321b160b083a3b2b3a2b1a2635261526052b132a132a32173216321532150213210 box22753_2_gram3_run0_eq (run_from_eq row22753Orientation.signs 32 41 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b160 box22753_2_gram3_run32_eq (run_from_eq row22753Orientation.signs 32 9 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a265 box22753_2_gram3_run64_eq (box22753_2_gram3_run96_eq)))

def box22753_2_gram3 : Tree 12 := .close 105 0x4321431043b840b7b4a7b487428782967086847692a3b0839863a753a253a3b273b2b3827562a73286b176b1b78186718271b7618461b2618261b0618061706140617621b321649073b8b386b1867186a26571a4a674b1a2a732813286b1768186718271b761b26182614061a6217621649073b8b18771a4a3b2a1b2b3a2b1a2a73281328271b761b26182617621a321b16073b871a4b0838163a3b2a1b2b3a2b1a2a732a13286b1b781b761b2617621a321b160b083a3b2b3a2b1a2635261526052b132a132a32173216321532150213210
private theorem box22753_2_gram3_checked : box22753_2_gram3.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box22753_2_gram3_run (by decide +kernel)

def box22753_2_gram1 : Tree 12 := .split 22 0xb0616490b083b3a2b1a26052a3215021b1324061a341b3212160b1a5a3b2a1526052b5328061502161203210 1 2 (69718564576199) box22753_2_gram2 box22753_2_gram3
private theorem box22753_2_gram1_checked : box22753_2_gram1.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22753_2_gram1_run box22753_2_gram1_left_eq box22753_2_gram1_right_eq box22753_2_gram2_checked box22753_2_gram3_checked

private def box22753_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram0_right.bind (run row22753Orientation.signs 32 0x813286b1826181328261a1b286b1b160b083b3a2b1a2b06180618231a321a3b2a1b2b1a26152605221303210b132b321502121303210b1a5b532a132a34121303210a3b2a15221303210))).map Grid.toRows)
private def box22753_2_gram4_run0 : Option (Grid 12) := box22753_2_gram4_run0Rows.map Grid.ofRows
private theorem box22753_2_gram4_run0_eq : (box22753_2_gram0_right.bind (run row22753Orientation.signs 32 0x813286b1826181328261a1b286b1b160b083b3a2b1a2b06180618231a321a3b2a1b2b1a26152605221303210b132b321502121303210b1a5b532a132a34121303210a3b2a15221303210)) = box22753_2_gram4_run0 := by decide +kernel

private def box22753_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram4_run0.bind (run row22753Orientation.signs 5 0x813286b1826181328261))).map Grid.toRows)
private def box22753_2_gram4_run32 : Option (Grid 12) := box22753_2_gram4_run32Rows.map Grid.ofRows
private theorem box22753_2_gram4_run32_eq : (box22753_2_gram4_run0.bind (run row22753Orientation.signs 5 0x813286b1826181328261)) = box22753_2_gram4_run32 := by decide +kernel

private theorem box22753_2_gram4_run : box22753_2_gram0_right.bind (run row22753Orientation.signs 37 0x813286b1826181328261a1b286b1b160b083b3a2b1a2b06180618231a321a3b2a1b2b1a26152605221303210b132b321502121303210b1a5b532a132a34121303210a3b2a15221303210) = box22753_2_gram4_run32 :=
  run_from_eq row22753Orientation.signs 32 5 0x813286b1826181328261a1b286b1b160b083b3a2b1a2b06180618231a321a3b2a1b2b1a26152605221303210b132b321502121303210b1a5b532a132a34121303210a3b2a15221303210 box22753_2_gram4_run0_eq (box22753_2_gram4_run32_eq)

private def box22753_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram4_run32 0 0 1 2 (94754654757337) false).map Grid.toRows)
private def box22753_2_gram4_left : Option (Grid 12) := box22753_2_gram4_leftRows.map Grid.ofRows
private theorem box22753_2_gram4_left_eq : splitChild? row22753Orientation.signs box22753_2_gram4_run32 0 0 1 2 (94754654757337) false = box22753_2_gram4_left := by decide +kernel

private def box22753_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_2_gram4_run32 0 0 1 2 (94754654757337) true).map Grid.toRows)
private def box22753_2_gram4_right : Option (Grid 12) := box22753_2_gram4_rightRows.map Grid.ofRows
private theorem box22753_2_gram4_right_eq : splitChild? row22753Orientation.signs box22753_2_gram4_run32 0 0 1 2 (94754654757337) true = box22753_2_gram4_right := by decide +kernel

private def box22753_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram4_left.bind (run row22753Orientation.signs 32 0xa09490a3a953a3b2b382b281b2618261a251a051a321a940a1b69586b1869863a0b2b1a2813286b1b2618261406186218521a1b6b186b1a263526152605281328261a05185318231a6218621532150213210))).map Grid.toRows)
private def box22753_2_gram5_run0 : Option (Grid 12) := box22753_2_gram5_run0Rows.map Grid.ofRows
private theorem box22753_2_gram5_run0_eq : (box22753_2_gram4_left.bind (run row22753Orientation.signs 32 0xa09490a3a953a3b2b382b281b2618261a251a051a321a940a1b69586b1869863a0b2b1a2813286b1b2618261406186218521a1b6b186b1a263526152605281328261a05185318231a6218621532150213210)) = box22753_2_gram5_run0 := by decide +kernel

private def box22753_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram5_run0.bind (run row22753Orientation.signs 9 0xa09490a3a953a3b2b382b281b2618261a251))).map Grid.toRows)
private def box22753_2_gram5_run32 : Option (Grid 12) := box22753_2_gram5_run32Rows.map Grid.ofRows
private theorem box22753_2_gram5_run32_eq : (box22753_2_gram5_run0.bind (run row22753Orientation.signs 9 0xa09490a3a953a3b2b382b281b2618261a251)) = box22753_2_gram5_run32 := by decide +kernel

private theorem box22753_2_gram5_run : box22753_2_gram4_left.bind (run row22753Orientation.signs 41 0xa09490a3a953a3b2b382b281b2618261a251a051a321a940a1b69586b1869863a0b2b1a2813286b1b2618261406186218521a1b6b186b1a263526152605281328261a05185318231a6218621532150213210) = box22753_2_gram5_run32 :=
  run_from_eq row22753Orientation.signs 32 9 0xa09490a3a953a3b2b382b281b2618261a251a051a321a940a1b69586b1869863a0b2b1a2813286b1b2618261406186218521a1b6b186b1a263526152605281328261a05185318231a6218621532150213210 box22753_2_gram5_run0_eq (box22753_2_gram5_run32_eq)

def box22753_2_gram5 : Tree 12 := .close 41 0xa09490a3a953a3b2b382b281b2618261a251a051a321a940a1b69586b1869863a0b2b1a2813286b1b2618261406186218521a1b6b186b1a263526152605281328261a05185318231a6218621532150213210
private theorem box22753_2_gram5_checked : box22753_2_gram5.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box22753_2_gram5_run (by decide +kernel)

private def box22753_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_2_gram4_right.bind (run row22753Orientation.signs 20 0x81b2b1a2816286b1b281b2618261a251823121303210a1b2b1a2b182615281328261823121303210))).map Grid.toRows)
private def box22753_2_gram6_run0 : Option (Grid 12) := box22753_2_gram6_run0Rows.map Grid.ofRows
private theorem box22753_2_gram6_run0_eq : (box22753_2_gram4_right.bind (run row22753Orientation.signs 20 0x81b2b1a2816286b1b281b2618261a251823121303210a1b2b1a2b182615281328261823121303210)) = box22753_2_gram6_run0 := by decide +kernel

private theorem box22753_2_gram6_run : box22753_2_gram4_right.bind (run row22753Orientation.signs 20 0x81b2b1a2816286b1b281b2618261a251823121303210a1b2b1a2b182615281328261823121303210) = box22753_2_gram6_run0 :=
  box22753_2_gram6_run0_eq

def box22753_2_gram6 : Tree 12 := .close 20 0x81b2b1a2816286b1b281b2618261a251823121303210a1b2b1a2b182615281328261823121303210
private theorem box22753_2_gram6_checked : box22753_2_gram6.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box22753_2_gram6_run (by decide +kernel)

def box22753_2_gram4 : Tree 12 := .split 37 0x813286b1826181328261a1b286b1b160b083b3a2b1a2b06180618231a321a3b2a1b2b1a26152605221303210b132b321502121303210b1a5b532a132a34121303210a3b2a15221303210 1 2 (94754654757337) box22753_2_gram5 box22753_2_gram6
private theorem box22753_2_gram4_checked : box22753_2_gram4.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22753_2_gram4_run box22753_2_gram4_left_eq box22753_2_gram4_right_eq box22753_2_gram5_checked box22753_2_gram6_checked

def box22753_2_gram0 : Tree 12 := .split 10 0x21303210a395b164b06286716490439021602130 1 2 (84597177742624) box22753_2_gram1 box22753_2_gram4
private theorem box22753_2_gram0_checked : box22753_2_gram0.checkToFrom row22753Orientation.signs (fun _ => false) box22753_2_start = true :=
  Tree.checkToFrom_split_eq box22753_2_gram0_run box22753_2_gram0_left_eq box22753_2_gram0_right_eq box22753_2_gram1_checked box22753_2_gram4_checked

def box22753_2 : CoherenceTree 12 := .box box22753_2_gram0

theorem box22753_2_checked : box22753_2.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22753Pattern) (s := row22753Orientation.signs) (cuts := row22753Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box22753_2_gram0)
    box22753_2_start_eq box22753_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
