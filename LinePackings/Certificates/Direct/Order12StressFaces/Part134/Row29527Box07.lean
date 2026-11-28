module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29527_7_start : Option (Grid 12) := box29527_7_startRows.map Grid.ofRows
private theorem box29527_7_start_eq : (some (angleStart row29527Pattern row29527Cuts (207482242207841, 207851678114774))) = box29527_7_start := by decide +kernel

private def box29527_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_start.bind (run row29527Orientation.signs 7 0x9473a043b072b791327073407310))).map Grid.toRows)
private def box29527_7_gram0_run0 : Option (Grid 12) := box29527_7_gram0_run0Rows.map Grid.ofRows
private theorem box29527_7_gram0_run0_eq : (box29527_7_start.bind (run row29527Orientation.signs 7 0x9473a043b072b791327073407310)) = box29527_7_gram0_run0 := by decide +kernel

private theorem box29527_7_gram0_run : box29527_7_start.bind (run row29527Orientation.signs 7 0x9473a043b072b791327073407310) = box29527_7_gram0_run0 :=
  box29527_7_gram0_run0_eq

private def box29527_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_run0 0 0 2 4 (-104667230148209) false).map Grid.toRows)
private def box29527_7_gram0_left : Option (Grid 12) := box29527_7_gram0_leftRows.map Grid.ofRows
private theorem box29527_7_gram0_left_eq : splitChild? row29527Orientation.signs box29527_7_gram0_run0 0 0 2 4 (-104667230148209) false = box29527_7_gram0_left := by decide +kernel

private def box29527_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_run0 0 0 2 4 (-104667230148209) true).map Grid.toRows)
private def box29527_7_gram0_right : Option (Grid 12) := box29527_7_gram0_rightRows.map Grid.ofRows
private theorem box29527_7_gram0_right_eq : splitChild? row29527Orientation.signs box29527_7_gram0_run0 0 0 2 4 (-104667230148209) true = box29527_7_gram0_right := by decide +kernel

private theorem box29527_7_gram1_run : box29527_7_gram0_left.bind (run row29527Orientation.signs 0 0x0) = box29527_7_gram0_left :=
  run_from_zero row29527Orientation.signs 0 box29527_7_gram0_left

private def box29527_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_left 0 0 2 4 (-140010198762007) false).map Grid.toRows)
private def box29527_7_gram1_left : Option (Grid 12) := box29527_7_gram1_leftRows.map Grid.ofRows
private theorem box29527_7_gram1_left_eq : splitChild? row29527Orientation.signs box29527_7_gram0_left 0 0 2 4 (-140010198762007) false = box29527_7_gram1_left := by decide +kernel

private def box29527_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_left 0 0 2 4 (-140010198762007) true).map Grid.toRows)
private def box29527_7_gram1_right : Option (Grid 12) := box29527_7_gram1_rightRows.map Grid.ofRows
private theorem box29527_7_gram1_right_eq : splitChild? row29527Orientation.signs box29527_7_gram0_left 0 0 2 4 (-140010198762007) true = box29527_7_gram1_right := by decide +kernel

private def box29527_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_7_gram2_run0 : Option (Grid 12) := box29527_7_gram2_run0Rows.map Grid.ofRows
private theorem box29527_7_gram2_run0_eq : (box29527_7_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_7_gram2_run0 := by decide +kernel

private theorem box29527_7_gram2_run : box29527_7_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_7_gram2_run0 :=
  box29527_7_gram2_run0_eq

def box29527_7_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_7_gram2_checked : box29527_7_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_7_gram2_run (by decide +kernel)

private def box29527_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram1_right.bind (run row29527Orientation.signs 2 0xa2646472))).map Grid.toRows)
private def box29527_7_gram3_run0 : Option (Grid 12) := box29527_7_gram3_run0Rows.map Grid.ofRows
private theorem box29527_7_gram3_run0_eq : (box29527_7_gram1_right.bind (run row29527Orientation.signs 2 0xa2646472)) = box29527_7_gram3_run0 := by decide +kernel

private theorem box29527_7_gram3_run : box29527_7_gram1_right.bind (run row29527Orientation.signs 2 0xa2646472) = box29527_7_gram3_run0 :=
  box29527_7_gram3_run0_eq

private def box29527_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram3_run0 0 0 2 4 (-122338714455108) false).map Grid.toRows)
private def box29527_7_gram3_left : Option (Grid 12) := box29527_7_gram3_leftRows.map Grid.ofRows
private theorem box29527_7_gram3_left_eq : splitChild? row29527Orientation.signs box29527_7_gram3_run0 0 0 2 4 (-122338714455108) false = box29527_7_gram3_left := by decide +kernel

private def box29527_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram3_run0 0 0 2 4 (-122338714455108) true).map Grid.toRows)
private def box29527_7_gram3_right : Option (Grid 12) := box29527_7_gram3_rightRows.map Grid.ofRows
private theorem box29527_7_gram3_right_eq : splitChild? row29527Orientation.signs box29527_7_gram3_run0 0 0 2 4 (-122338714455108) true = box29527_7_gram3_right := by decide +kernel

private def box29527_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram3_left.bind (run row29527Orientation.signs 32 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321b47063407140b2a8327452639143b4827062ba5263426042b291b071947073406340b2a884a663743274a2649143904364727062ba5260429432b291b4212140))).map Grid.toRows)
private def box29527_7_gram4_run0 : Option (Grid 12) := box29527_7_gram4_run0Rows.map Grid.ofRows
private theorem box29527_7_gram4_run0_eq : (box29527_7_gram3_left.bind (run row29527Orientation.signs 32 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321b47063407140b2a8327452639143b4827062ba5263426042b291b071947073406340b2a884a663743274a2649143904364727062ba5260429432b291b4212140)) = box29527_7_gram4_run0 := by decide +kernel

private def box29527_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram4_run0.bind (run row29527Orientation.signs 24 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321))).map Grid.toRows)
private def box29527_7_gram4_run32 : Option (Grid 12) := box29527_7_gram4_run32Rows.map Grid.ofRows
private theorem box29527_7_gram4_run32_eq : (box29527_7_gram4_run0.bind (run row29527Orientation.signs 24 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321)) = box29527_7_gram4_run32 := by decide +kernel

private theorem box29527_7_gram4_run : box29527_7_gram3_left.bind (run row29527Orientation.signs 56 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321b47063407140b2a8327452639143b4827062ba5263426042b291b071947073406340b2a884a663743274a2649143904364727062ba5260429432b291b4212140) = box29527_7_gram4_run32 :=
  run_from_eq row29527Orientation.signs 32 24 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321b47063407140b2a8327452639143b4827062ba5263426042b291b071947073406340b2a884a663743274a2649143904364727062ba5260429432b291b4212140 box29527_7_gram4_run0_eq (box29527_7_gram4_run32_eq)

def box29527_7_gram4 : Tree 12 := .close 56 0xb2a8b274ba64a264a653b482b672b472b2715321a2b8b2a884a6ba64a2645263a653b482b672b472b642b791b2915321b47063407140b2a8327452639143b4827062ba5263426042b291b071947073406340b2a884a663743274a2649143904364727062ba5260429432b291b4212140
private theorem box29527_7_gram4_checked : box29527_7_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box29527_7_gram4_run (by decide +kernel)

private def box29527_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram3_right.bind (run row29527Orientation.signs 32 0x32b9b2a8b3a5a364a264ba53a653b392ba3253212140b2a8b3a5a36452632143b392ba70a740634032406320b2a83274a064a08280727062ba52874263426042b791b0717340714084a6a26464727042))).map Grid.toRows)
private def box29527_7_gram5_run0 : Option (Grid 12) := box29527_7_gram5_run0Rows.map Grid.ofRows
private theorem box29527_7_gram5_run0_eq : (box29527_7_gram3_right.bind (run row29527Orientation.signs 32 0x32b9b2a8b3a5a364a264ba53a653b392ba3253212140b2a8b3a5a36452632143b392ba70a740634032406320b2a83274a064a08280727062ba52874263426042b791b0717340714084a6a26464727042)) = box29527_7_gram5_run0 := by decide +kernel

private def box29527_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram5_run0.bind (run row29527Orientation.signs 8 0x32b9b2a8b3a5a364a264ba53a653b392))).map Grid.toRows)
private def box29527_7_gram5_run32 : Option (Grid 12) := box29527_7_gram5_run32Rows.map Grid.ofRows
private theorem box29527_7_gram5_run32_eq : (box29527_7_gram5_run0.bind (run row29527Orientation.signs 8 0x32b9b2a8b3a5a364a264ba53a653b392)) = box29527_7_gram5_run32 := by decide +kernel

private theorem box29527_7_gram5_run : box29527_7_gram3_right.bind (run row29527Orientation.signs 40 0x32b9b2a8b3a5a364a264ba53a653b392ba3253212140b2a8b3a5a36452632143b392ba70a740634032406320b2a83274a064a08280727062ba52874263426042b791b0717340714084a6a26464727042) = box29527_7_gram5_run32 :=
  run_from_eq row29527Orientation.signs 32 8 0x32b9b2a8b3a5a364a264ba53a653b392ba3253212140b2a8b3a5a36452632143b392ba70a740634032406320b2a83274a064a08280727062ba52874263426042b791b0717340714084a6a26464727042 box29527_7_gram5_run0_eq (box29527_7_gram5_run32_eq)

def box29527_7_gram5 : Tree 12 := .close 40 0x32b9b2a8b3a5a364a264ba53a653b392ba3253212140b2a8b3a5a36452632143b392ba70a740634032406320b2a83274a064a08280727062ba52874263426042b791b0717340714084a6a26464727042
private theorem box29527_7_gram5_checked : box29527_7_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_7_gram5_run (by decide +kernel)

def box29527_7_gram3 : Tree 12 := .split 2 0xa2646472 2 4 (-122338714455108) box29527_7_gram4 box29527_7_gram5
private theorem box29527_7_gram3_checked : box29527_7_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_7_gram3_run box29527_7_gram3_left_eq box29527_7_gram3_right_eq box29527_7_gram4_checked box29527_7_gram5_checked

def box29527_7_gram1 : Tree 12 := .split 0 0x0 2 4 (-140010198762007) box29527_7_gram2 box29527_7_gram3
private theorem box29527_7_gram1_checked : box29527_7_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_7_gram1_run box29527_7_gram1_left_eq box29527_7_gram1_right_eq box29527_7_gram2_checked box29527_7_gram3_checked

private theorem box29527_7_gram6_run : box29527_7_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_7_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_7_gram0_right

private def box29527_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_right 0 0 2 4 (-66632705274276) false).map Grid.toRows)
private def box29527_7_gram6_left : Option (Grid 12) := box29527_7_gram6_leftRows.map Grid.ofRows
private theorem box29527_7_gram6_left_eq : splitChild? row29527Orientation.signs box29527_7_gram0_right 0 0 2 4 (-66632705274276) false = box29527_7_gram6_left := by decide +kernel

private def box29527_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_7_gram0_right 0 0 2 4 (-66632705274276) true).map Grid.toRows)
private def box29527_7_gram6_right : Option (Grid 12) := box29527_7_gram6_rightRows.map Grid.ofRows
private theorem box29527_7_gram6_right_eq : splitChild? row29527Orientation.signs box29527_7_gram0_right 0 0 2 4 (-66632705274276) true = box29527_7_gram6_right := by decide +kernel

private def box29527_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram6_left.bind (run row29527Orientation.signs 32 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740734084a6a0866043706286428042639784a6604396428642b071634084206320639784a63274a064806494739642864260427340714084a69472647260727042))).map Grid.toRows)
private def box29527_7_gram7_run0 : Option (Grid 12) := box29527_7_gram7_run0Rows.map Grid.ofRows
private theorem box29527_7_gram7_run0_eq : (box29527_7_gram6_left.bind (run row29527Orientation.signs 32 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740734084a6a0866043706286428042639784a6604396428642b071634084206320639784a63274a064806494739642864260427340714084a69472647260727042)) = box29527_7_gram7_run0 := by decide +kernel

private def box29527_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram7_run0.bind (run row29527Orientation.signs 32 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740))).map Grid.toRows)
private def box29527_7_gram7_run32 : Option (Grid 12) := box29527_7_gram7_run32Rows.map Grid.ofRows
private theorem box29527_7_gram7_run32_eq : (box29527_7_gram7_run0.bind (run row29527Orientation.signs 32 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740)) = box29527_7_gram7_run32 := by decide +kernel

private def box29527_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram7_run32.bind (run row29527Orientation.signs 15 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b4914231))).map Grid.toRows)
private def box29527_7_gram7_run64 : Option (Grid 12) := box29527_7_gram7_run64Rows.map Grid.ofRows
private theorem box29527_7_gram7_run64_eq : (box29527_7_gram7_run32.bind (run row29527Orientation.signs 15 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b4914231)) = box29527_7_gram7_run64 := by decide +kernel

private theorem box29527_7_gram7_run : box29527_7_gram6_left.bind (run row29527Orientation.signs 79 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740734084a6a0866043706286428042639784a6604396428642b071634084206320639784a63274a064806494739642864260427340714084a69472647260727042) = box29527_7_gram7_run64 :=
  run_from_eq row29527Orientation.signs 32 47 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740734084a6a0866043706286428042639784a6604396428642b071634084206320639784a63274a064806494739642864260427340714084a69472647260727042 box29527_7_gram7_run0_eq (run_from_eq row29527Orientation.signs 32 15 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740 box29527_7_gram7_run32_eq (box29527_7_gram7_run64_eq))

def box29527_7_gram7 : Tree 12 := .close 79 0x8420421042b994b8b4a8b2a884a6a264a65364729842864298b1b49142315321ba70b470a74063408140214021308120639784a6a08652a3526391432143604386429432b791b071b041734032407140b4a86397a28432747062ba70a740734084a6a0866043706286428042639784a6604396428642b071634084206320639784a63274a064806494739642864260427340714084a69472647260727042
private theorem box29527_7_gram7_checked : box29527_7_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box29527_7_gram7_run (by decide +kernel)

private def box29527_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_7_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_7_gram8_run0 : Option (Grid 12) := box29527_7_gram8_run0Rows.map Grid.ofRows
private theorem box29527_7_gram8_run0_eq : (box29527_7_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_7_gram8_run0 := by decide +kernel

private theorem box29527_7_gram8_run : box29527_7_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_7_gram8_run0 :=
  box29527_7_gram8_run0_eq

def box29527_7_gram8 : Tree 12 := .close 3 0x947294323240
private theorem box29527_7_gram8_checked : box29527_7_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box29527_7_gram8_run (by decide +kernel)

def box29527_7_gram6 : Tree 12 := .split 0 0x0 2 4 (-66632705274276) box29527_7_gram7 box29527_7_gram8
private theorem box29527_7_gram6_checked : box29527_7_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_7_gram6_run box29527_7_gram6_left_eq box29527_7_gram6_right_eq box29527_7_gram7_checked box29527_7_gram8_checked

def box29527_7_gram0 : Tree 12 := .split 7 0x9473a043b072b791327073407310 2 4 (-104667230148209) box29527_7_gram1 box29527_7_gram6
private theorem box29527_7_gram0_checked : box29527_7_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_7_start = true :=
  Tree.checkToFrom_split_eq box29527_7_gram0_run box29527_7_gram0_left_eq box29527_7_gram0_right_eq box29527_7_gram1_checked box29527_7_gram6_checked

def box29527_7 : CoherenceTree 12 := .box box29527_7_gram0

theorem box29527_7_checked : box29527_7.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29527_7_gram0)
    box29527_7_start_eq box29527_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
