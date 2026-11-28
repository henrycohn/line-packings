module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_10_gram52_run : box27928_10_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram0_right

private def box27928_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram0_right 0 0 1 6 (75477176692933) false).map Grid.toRows)
private def box27928_10_gram52_left : Option (Grid 12) := box27928_10_gram52_leftRows.map Grid.ofRows
private theorem box27928_10_gram52_left_eq : splitChild? row27928Orientation.signs box27928_10_gram0_right 0 0 1 6 (75477176692933) false = box27928_10_gram52_left := by decide +kernel

private def box27928_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram0_right 0 0 1 6 (75477176692933) true).map Grid.toRows)
private def box27928_10_gram52_right : Option (Grid 12) := box27928_10_gram52_rightRows.map Grid.ofRows
private theorem box27928_10_gram52_right_eq : splitChild? row27928Orientation.signs box27928_10_gram0_right 0 0 1 6 (75477176692933) true = box27928_10_gram52_right := by decide +kernel

private theorem box27928_10_gram53_run : box27928_10_gram52_left.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram52_left :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram52_left

private def box27928_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram52_left 0 0 1 9 (159130434436731) false).map Grid.toRows)
private def box27928_10_gram53_left : Option (Grid 12) := box27928_10_gram53_leftRows.map Grid.ofRows
private theorem box27928_10_gram53_left_eq : splitChild? row27928Orientation.signs box27928_10_gram52_left 0 0 1 9 (159130434436731) false = box27928_10_gram53_left := by decide +kernel

private def box27928_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram52_left 0 0 1 9 (159130434436731) true).map Grid.toRows)
private def box27928_10_gram53_right : Option (Grid 12) := box27928_10_gram53_rightRows.map Grid.ofRows
private theorem box27928_10_gram53_right_eq : splitChild? row27928Orientation.signs box27928_10_gram52_left 0 0 1 9 (159130434436731) true = box27928_10_gram53_right := by decide +kernel

private def box27928_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram53_left.bind (run row27928Orientation.signs 2 0x21909031))).map Grid.toRows)
private def box27928_10_gram54_run0 : Option (Grid 12) := box27928_10_gram54_run0Rows.map Grid.ofRows
private theorem box27928_10_gram54_run0_eq : (box27928_10_gram53_left.bind (run row27928Orientation.signs 2 0x21909031)) = box27928_10_gram54_run0 := by decide +kernel

private theorem box27928_10_gram54_run : box27928_10_gram53_left.bind (run row27928Orientation.signs 2 0x21909031) = box27928_10_gram54_run0 :=
  box27928_10_gram54_run0_eq

private def box27928_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram54_run0 0 0 1 6 (49941447778591) false).map Grid.toRows)
private def box27928_10_gram54_left : Option (Grid 12) := box27928_10_gram54_leftRows.map Grid.ofRows
private theorem box27928_10_gram54_left_eq : splitChild? row27928Orientation.signs box27928_10_gram54_run0 0 0 1 6 (49941447778591) false = box27928_10_gram54_left := by decide +kernel

private def box27928_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram54_run0 0 0 1 6 (49941447778591) true).map Grid.toRows)
private def box27928_10_gram54_right : Option (Grid 12) := box27928_10_gram54_rightRows.map Grid.ofRows
private theorem box27928_10_gram54_right_eq : splitChild? row27928Orientation.signs box27928_10_gram54_run0 0 0 1 6 (49941447778591) true = box27928_10_gram54_right := by decide +kernel

private def box27928_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram54_left.bind (run row27928Orientation.signs 3 0x546150616031))).map Grid.toRows)
private def box27928_10_gram55_run0 : Option (Grid 12) := box27928_10_gram55_run0Rows.map Grid.ofRows
private theorem box27928_10_gram55_run0_eq : (box27928_10_gram54_left.bind (run row27928Orientation.signs 3 0x546150616031)) = box27928_10_gram55_run0 := by decide +kernel

private theorem box27928_10_gram55_run : box27928_10_gram54_left.bind (run row27928Orientation.signs 3 0x546150616031) = box27928_10_gram55_run0 :=
  box27928_10_gram55_run0_eq

private def box27928_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram55_run0 0 0 1 9 (137375058763999) false).map Grid.toRows)
private def box27928_10_gram55_left : Option (Grid 12) := box27928_10_gram55_leftRows.map Grid.ofRows
private theorem box27928_10_gram55_left_eq : splitChild? row27928Orientation.signs box27928_10_gram55_run0 0 0 1 9 (137375058763999) false = box27928_10_gram55_left := by decide +kernel

private def box27928_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram55_run0 0 0 1 9 (137375058763999) true).map Grid.toRows)
private def box27928_10_gram55_right : Option (Grid 12) := box27928_10_gram55_rightRows.map Grid.ofRows
private theorem box27928_10_gram55_right_eq : splitChild? row27928Orientation.signs box27928_10_gram55_run0 0 0 1 9 (137375058763999) true = box27928_10_gram55_right := by decide +kernel

private def box27928_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram55_left.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210a2966092a062439132919231602194a021303210a296a0628691a2913291a081926152618431602121303210a1968193a0624391a29132918091823190312190))).map Grid.toRows)
private def box27928_10_gram56_run0 : Option (Grid 12) := box27928_10_gram56_run0Rows.map Grid.ofRows
private theorem box27928_10_gram56_run0_eq : (box27928_10_gram55_left.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210a2966092a062439132919231602194a021303210a296a0628691a2913291a081926152618431602121303210a1968193a0624391a29132918091823190312190)) = box27928_10_gram56_run0 := by decide +kernel

private def box27928_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram56_run0.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210))).map Grid.toRows)
private def box27928_10_gram56_run32 : Option (Grid 12) := box27928_10_gram56_run32Rows.map Grid.ofRows
private theorem box27928_10_gram56_run32_eq : (box27928_10_gram56_run0.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210)) = box27928_10_gram56_run32 := by decide +kernel

private def box27928_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram56_run32.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b25140519541543192319031503153216021))).map Grid.toRows)
private def box27928_10_gram56_run64 : Option (Grid 12) := box27928_10_gram56_run64Rows.map Grid.ofRows
private theorem box27928_10_gram56_run64_eq : (box27928_10_gram56_run32.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b25140519541543192319031503153216021)) = box27928_10_gram56_run64 := by decide +kernel

private def box27928_10_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram56_run64.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321))).map Grid.toRows)
private def box27928_10_gram56_run96 : Option (Grid 12) := box27928_10_gram56_run96Rows.map Grid.ofRows
private theorem box27928_10_gram56_run96_eq : (box27928_10_gram56_run64.bind (run row27928Orientation.signs 32 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321)) = box27928_10_gram56_run96 := by decide +kernel

private def box27928_10_gram56_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram56_run96.bind (run row27928Orientation.signs 15 0x8174716464a38193639271828472a3529132849143918291429132919481))).map Grid.toRows)
private def box27928_10_gram56_run128 : Option (Grid 12) := box27928_10_gram56_run128Rows.map Grid.ofRows
private theorem box27928_10_gram56_run128_eq : (box27928_10_gram56_run96.bind (run row27928Orientation.signs 15 0x8174716464a38193639271828472a3529132849143918291429132919481)) = box27928_10_gram56_run128 := by decide +kernel

private theorem box27928_10_gram56_run : box27928_10_gram55_left.bind (run row27928Orientation.signs 143 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210a2966092a062439132919231602194a021303210a296a0628691a2913291a081926152618431602121303210a1968193a0624391a29132918091823190312190) = box27928_10_gram56_run128 :=
  run_from_eq row27928Orientation.signs 32 111 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210a2966092a062439132919231602194a021303210a296a0628691a2913291a081926152618431602121303210a1968193a0624391a29132918091823190312190 box27928_10_gram56_run0_eq (run_from_eq row27928Orientation.signs 32 79 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210 box27928_10_gram56_run32_eq (run_from_eq row27928Orientation.signs 32 47 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b25140519541543192319031503153216021 box27928_10_gram56_run64_eq (run_from_eq row27928Orientation.signs 32 15 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321 box27928_10_gram56_run96_eq (box27928_10_gram56_run128_eq))))

def box27928_10_gram56 : Tree 12 := .close 143 0x8174716464a38193639271828472a35291328491439182914291329194818271923187217621532194a05290321084b7a596a2965296a3957164829381932193a06291326491329184618261b45140519541543192319031872176215321602195a094a03210a596a296a09571a482938193219376a26092b182a762a162a062913286916491439132918261b2514051954154319231903150315321602194a021309520321050a9a2965296a095829381936092b182a0629132a39143918291329182615261b251405195415431923150315321602194a0213095203210a2966092a062439132919231602194a021303210a296a0628691a2913291a081926152618431602121303210a1968193a0624391a29132918091823190312190
private theorem box27928_10_gram56_checked : box27928_10_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram56_run (by decide +kernel)

private def box27928_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291))).map Grid.toRows)
private def box27928_10_gram57_run0 : Option (Grid 12) := box27928_10_gram57_run0Rows.map Grid.ofRows
private theorem box27928_10_gram57_run0_eq : (box27928_10_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291)) = box27928_10_gram57_run0 := by decide +kernel

private theorem box27928_10_gram57_run : box27928_10_gram55_right.bind (run row27928Orientation.signs 5 0x93212130321021963291) = box27928_10_gram57_run0 :=
  box27928_10_gram57_run0_eq

def box27928_10_gram57 : Tree 12 := .close 5 0x93212130321021963291
private theorem box27928_10_gram57_checked : box27928_10_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram57_run (by decide +kernel)

def box27928_10_gram55 : Tree 12 := .split 3 0x546150616031 1 9 (137375058763999) box27928_10_gram56 box27928_10_gram57
private theorem box27928_10_gram55_checked : box27928_10_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram55_run box27928_10_gram55_left_eq box27928_10_gram55_right_eq box27928_10_gram56_checked box27928_10_gram57_checked

private def box27928_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram54_right.bind (run row27928Orientation.signs 5 0x90219120921021969162))).map Grid.toRows)
private def box27928_10_gram58_run0 : Option (Grid 12) := box27928_10_gram58_run0Rows.map Grid.ofRows
private theorem box27928_10_gram58_run0_eq : (box27928_10_gram54_right.bind (run row27928Orientation.signs 5 0x90219120921021969162)) = box27928_10_gram58_run0 := by decide +kernel

private theorem box27928_10_gram58_run : box27928_10_gram54_right.bind (run row27928Orientation.signs 5 0x90219120921021969162) = box27928_10_gram58_run0 :=
  box27928_10_gram58_run0_eq

def box27928_10_gram58 : Tree 12 := .close 5 0x90219120921021969162
private theorem box27928_10_gram58_checked : box27928_10_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram58_run (by decide +kernel)

def box27928_10_gram54 : Tree 12 := .split 2 0x21909031 1 6 (49941447778591) box27928_10_gram55 box27928_10_gram58
private theorem box27928_10_gram54_checked : box27928_10_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram54_run box27928_10_gram54_left_eq box27928_10_gram54_right_eq box27928_10_gram55_checked box27928_10_gram58_checked

private def box27928_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram53_right.bind (run row27928Orientation.signs 4 0x3120219632959531))).map Grid.toRows)
private def box27928_10_gram59_run0 : Option (Grid 12) := box27928_10_gram59_run0Rows.map Grid.ofRows
private theorem box27928_10_gram59_run0_eq : (box27928_10_gram53_right.bind (run row27928Orientation.signs 4 0x3120219632959531)) = box27928_10_gram59_run0 := by decide +kernel

private theorem box27928_10_gram59_run : box27928_10_gram53_right.bind (run row27928Orientation.signs 4 0x3120219632959531) = box27928_10_gram59_run0 :=
  box27928_10_gram59_run0_eq

def box27928_10_gram59 : Tree 12 := .close 4 0x3120219632959531
private theorem box27928_10_gram59_checked : box27928_10_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram59_run (by decide +kernel)

def box27928_10_gram53 : Tree 12 := .split 0 0x0 1 9 (159130434436731) box27928_10_gram54 box27928_10_gram59
private theorem box27928_10_gram53_checked : box27928_10_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram53_run box27928_10_gram53_left_eq box27928_10_gram53_right_eq box27928_10_gram54_checked box27928_10_gram59_checked

private def box27928_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram52_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_10_gram60_run0 : Option (Grid 12) := box27928_10_gram60_run0Rows.map Grid.ofRows
private theorem box27928_10_gram60_run0_eq : (box27928_10_gram52_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_10_gram60_run0 := by decide +kernel

private theorem box27928_10_gram60_run : box27928_10_gram52_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_10_gram60_run0 :=
  box27928_10_gram60_run0_eq

def box27928_10_gram60 : Tree 12 := .close 2 0x31202196
private theorem box27928_10_gram60_checked : box27928_10_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram60_run (by decide +kernel)

def box27928_10_gram52 : Tree 12 := .split 0 0x0 1 6 (75477176692933) box27928_10_gram53 box27928_10_gram60
theorem box27928_10_gram52_checked : box27928_10_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram52_run box27928_10_gram52_left_eq box27928_10_gram52_right_eq box27928_10_gram53_checked box27928_10_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
