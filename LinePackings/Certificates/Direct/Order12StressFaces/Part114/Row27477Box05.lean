module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27477_5_start : Option (Grid 12) := box27477_5_startRows.map Grid.ofRows
private theorem box27477_5_start_eq : (some (angleStart row27477Pattern row27477Cuts (205635062673177, 206004498580110))) = box27477_5_start := by decide +kernel

private def box27477_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_start.bind (run row27477Orientation.signs 11 0x32102165652121656521216565212165652121509140))).map Grid.toRows)
private def box27477_5_gram0_run0 : Option (Grid 12) := box27477_5_gram0_run0Rows.map Grid.ofRows
private theorem box27477_5_gram0_run0_eq : (box27477_5_start.bind (run row27477Orientation.signs 11 0x32102165652121656521216565212165652121509140)) = box27477_5_gram0_run0 := by decide +kernel

private theorem box27477_5_gram0_run : box27477_5_start.bind (run row27477Orientation.signs 11 0x32102165652121656521216565212165652121509140) = box27477_5_gram0_run0 :=
  box27477_5_gram0_run0_eq

private def box27477_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram0_run0 0 0 1 7 (-114756288986715) false).map Grid.toRows)
private def box27477_5_gram0_left : Option (Grid 12) := box27477_5_gram0_leftRows.map Grid.ofRows
private theorem box27477_5_gram0_left_eq : splitChild? row27477Orientation.signs box27477_5_gram0_run0 0 0 1 7 (-114756288986715) false = box27477_5_gram0_left := by decide +kernel

private def box27477_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram0_run0 0 0 1 7 (-114756288986715) true).map Grid.toRows)
private def box27477_5_gram0_right : Option (Grid 12) := box27477_5_gram0_rightRows.map Grid.ofRows
private theorem box27477_5_gram0_right_eq : splitChild? row27477Orientation.signs box27477_5_gram0_run0 0 0 1 7 (-114756288986715) true = box27477_5_gram0_right := by decide +kernel

private def box27477_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram0_left.bind (run row27477Orientation.signs 2 0x70417621))).map Grid.toRows)
private def box27477_5_gram1_run0 : Option (Grid 12) := box27477_5_gram1_run0Rows.map Grid.ofRows
private theorem box27477_5_gram1_run0_eq : (box27477_5_gram0_left.bind (run row27477Orientation.signs 2 0x70417621)) = box27477_5_gram1_run0 := by decide +kernel

private theorem box27477_5_gram1_run : box27477_5_gram0_left.bind (run row27477Orientation.signs 2 0x70417621) = box27477_5_gram1_run0 :=
  box27477_5_gram1_run0_eq

private def box27477_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram1_run0 0 0 0 7 (80008294994494) false).map Grid.toRows)
private def box27477_5_gram1_left : Option (Grid 12) := box27477_5_gram1_leftRows.map Grid.ofRows
private theorem box27477_5_gram1_left_eq : splitChild? row27477Orientation.signs box27477_5_gram1_run0 0 0 0 7 (80008294994494) false = box27477_5_gram1_left := by decide +kernel

private def box27477_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram1_run0 0 0 0 7 (80008294994494) true).map Grid.toRows)
private def box27477_5_gram1_right : Option (Grid 12) := box27477_5_gram1_rightRows.map Grid.ofRows
private theorem box27477_5_gram1_right_eq : splitChild? row27477Orientation.signs box27477_5_gram1_run0 0 0 0 7 (80008294994494) true = box27477_5_gram1_right := by decide +kernel

private def box27477_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram1_left.bind (run row27477Orientation.signs 5 0x60213210213032707130))).map Grid.toRows)
private def box27477_5_gram2_run0 : Option (Grid 12) := box27477_5_gram2_run0Rows.map Grid.ofRows
private theorem box27477_5_gram2_run0_eq : (box27477_5_gram1_left.bind (run row27477Orientation.signs 5 0x60213210213032707130)) = box27477_5_gram2_run0 := by decide +kernel

private theorem box27477_5_gram2_run : box27477_5_gram1_left.bind (run row27477Orientation.signs 5 0x60213210213032707130) = box27477_5_gram2_run0 :=
  box27477_5_gram2_run0_eq

private def box27477_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram2_run0 0 0 1 7 (-146350322960607) false).map Grid.toRows)
private def box27477_5_gram2_left : Option (Grid 12) := box27477_5_gram2_leftRows.map Grid.ofRows
private theorem box27477_5_gram2_left_eq : splitChild? row27477Orientation.signs box27477_5_gram2_run0 0 0 1 7 (-146350322960607) false = box27477_5_gram2_left := by decide +kernel

private def box27477_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram2_run0 0 0 1 7 (-146350322960607) true).map Grid.toRows)
private def box27477_5_gram2_right : Option (Grid 12) := box27477_5_gram2_rightRows.map Grid.ofRows
private theorem box27477_5_gram2_right_eq : splitChild? row27477Orientation.signs box27477_5_gram2_run0 0 0 1 7 (-146350322960607) true = box27477_5_gram2_right := by decide +kernel

private def box27477_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram2_left.bind (run row27477Orientation.signs 27 0x916291329631923163219130213032106174926491739073428142519631732121303210917321736372635254718271327176217310))).map Grid.toRows)
private def box27477_5_gram3_run0 : Option (Grid 12) := box27477_5_gram3_run0Rows.map Grid.ofRows
private theorem box27477_5_gram3_run0_eq : (box27477_5_gram2_left.bind (run row27477Orientation.signs 27 0x916291329631923163219130213032106174926491739073428142519631732121303210917321736372635254718271327176217310)) = box27477_5_gram3_run0 := by decide +kernel

private theorem box27477_5_gram3_run : box27477_5_gram2_left.bind (run row27477Orientation.signs 27 0x916291329631923163219130213032106174926491739073428142519631732121303210917321736372635254718271327176217310) = box27477_5_gram3_run0 :=
  box27477_5_gram3_run0_eq

def box27477_5_gram3 : Tree 12 := .close 27 0x916291329631923163219130213032106174926491739073428142519631732121303210917321736372635254718271327176217310
private theorem box27477_5_gram3_checked : box27477_5_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram3_run (by decide +kernel)

private def box27477_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram2_right.bind (run row27477Orientation.signs 4 0x9541917454717651))).map Grid.toRows)
private def box27477_5_gram4_run0 : Option (Grid 12) := box27477_5_gram4_run0Rows.map Grid.ofRows
private theorem box27477_5_gram4_run0_eq : (box27477_5_gram2_right.bind (run row27477Orientation.signs 4 0x9541917454717651)) = box27477_5_gram4_run0 := by decide +kernel

private theorem box27477_5_gram4_run : box27477_5_gram2_right.bind (run row27477Orientation.signs 4 0x9541917454717651) = box27477_5_gram4_run0 :=
  box27477_5_gram4_run0_eq

private def box27477_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram4_run0 0 0 0 7 (49495924616090) false).map Grid.toRows)
private def box27477_5_gram4_left : Option (Grid 12) := box27477_5_gram4_leftRows.map Grid.ofRows
private theorem box27477_5_gram4_left_eq : splitChild? row27477Orientation.signs box27477_5_gram4_run0 0 0 0 7 (49495924616090) false = box27477_5_gram4_left := by decide +kernel

private def box27477_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram4_run0 0 0 0 7 (49495924616090) true).map Grid.toRows)
private def box27477_5_gram4_right : Option (Grid 12) := box27477_5_gram4_rightRows.map Grid.ofRows
private theorem box27477_5_gram4_right_eq : splitChild? row27477Orientation.signs box27477_5_gram4_run0 0 0 0 7 (49495924616090) true = box27477_5_gram4_right := by decide +kernel

private def box27477_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram4_left.bind (run row27477Orientation.signs 32 0x321021966194926492739653916291324271425163215321967095709170974021307320321063959175639492649573927352739073427142519231762165215321602196709570547043702130732063203210602150212130927032709740))).map Grid.toRows)
private def box27477_5_gram5_run0 : Option (Grid 12) := box27477_5_gram5_run0Rows.map Grid.ofRows
private theorem box27477_5_gram5_run0_eq : (box27477_5_gram4_left.bind (run row27477Orientation.signs 32 0x321021966194926492739653916291324271425163215321967095709170974021307320321063959175639492649573927352739073427142519231762165215321602196709570547043702130732063203210602150212130927032709740)) = box27477_5_gram5_run0 := by decide +kernel

private def box27477_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram5_run0.bind (run row27477Orientation.signs 16 0x3210219661949264927396539162913242714251632153219670957091709740))).map Grid.toRows)
private def box27477_5_gram5_run32 : Option (Grid 12) := box27477_5_gram5_run32Rows.map Grid.ofRows
private theorem box27477_5_gram5_run32_eq : (box27477_5_gram5_run0.bind (run row27477Orientation.signs 16 0x3210219661949264927396539162913242714251632153219670957091709740)) = box27477_5_gram5_run32 := by decide +kernel

private theorem box27477_5_gram5_run : box27477_5_gram4_left.bind (run row27477Orientation.signs 48 0x321021966194926492739653916291324271425163215321967095709170974021307320321063959175639492649573927352739073427142519231762165215321602196709570547043702130732063203210602150212130927032709740) = box27477_5_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 16 0x321021966194926492739653916291324271425163215321967095709170974021307320321063959175639492649573927352739073427142519231762165215321602196709570547043702130732063203210602150212130927032709740 box27477_5_gram5_run0_eq (box27477_5_gram5_run32_eq)

def box27477_5_gram5 : Tree 12 := .close 48 0x321021966194926492739653916291324271425163215321967095709170974021307320321063959175639492649573927352739073427142519231762165215321602196709570547043702130732063203210602150212130927032709740
private theorem box27477_5_gram5_checked : box27477_5_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram5_run (by decide +kernel)

private def box27477_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094607296703270))).map Grid.toRows)
private def box27477_5_gram6_run0 : Option (Grid 12) := box27477_5_gram6_run0Rows.map Grid.ofRows
private theorem box27477_5_gram6_run0_eq : (box27477_5_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094607296703270)) = box27477_5_gram6_run0 := by decide +kernel

private theorem box27477_5_gram6_run : box27477_5_gram4_right.bind (run row27477Orientation.signs 12 0x502196707620321060949670213076206094607296703270) = box27477_5_gram6_run0 :=
  box27477_5_gram6_run0_eq

private def box27477_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram6_run0 0 0 1 7 (-130553305973661) false).map Grid.toRows)
private def box27477_5_gram6_left : Option (Grid 12) := box27477_5_gram6_leftRows.map Grid.ofRows
private theorem box27477_5_gram6_left_eq : splitChild? row27477Orientation.signs box27477_5_gram6_run0 0 0 1 7 (-130553305973661) false = box27477_5_gram6_left := by decide +kernel

private def box27477_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram6_run0 0 0 1 7 (-130553305973661) true).map Grid.toRows)
private def box27477_5_gram6_right : Option (Grid 12) := box27477_5_gram6_rightRows.map Grid.ofRows
private theorem box27477_5_gram6_right_eq : splitChild? row27477Orientation.signs box27477_5_gram6_run0 0 0 1 7 (-130553305973661) true = box27477_5_gram6_right := by decide +kernel

private def box27477_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram6_left.bind (run row27477Orientation.signs 24 0x709690736072706276909670762060949764907340514031502196704350213097645073607254714371327176217310))).map Grid.toRows)
private def box27477_5_gram7_run0 : Option (Grid 12) := box27477_5_gram7_run0Rows.map Grid.ofRows
private theorem box27477_5_gram7_run0_eq : (box27477_5_gram6_left.bind (run row27477Orientation.signs 24 0x709690736072706276909670762060949764907340514031502196704350213097645073607254714371327176217310)) = box27477_5_gram7_run0 := by decide +kernel

private theorem box27477_5_gram7_run : box27477_5_gram6_left.bind (run row27477Orientation.signs 24 0x709690736072706276909670762060949764907340514031502196704350213097645073607254714371327176217310) = box27477_5_gram7_run0 :=
  box27477_5_gram7_run0_eq

def box27477_5_gram7 : Tree 12 := .close 24 0x709690736072706276909670762060949764907340514031502196704350213097645073607254714371327176217310
private theorem box27477_5_gram7_checked : box27477_5_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram7_run (by decide +kernel)

private def box27477_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram6_right.bind (run row27477Orientation.signs 2 0x92645471))).map Grid.toRows)
private def box27477_5_gram8_run0 : Option (Grid 12) := box27477_5_gram8_run0Rows.map Grid.ofRows
private theorem box27477_5_gram8_run0_eq : (box27477_5_gram6_right.bind (run row27477Orientation.signs 2 0x92645471)) = box27477_5_gram8_run0 := by decide +kernel

private theorem box27477_5_gram8_run : box27477_5_gram6_right.bind (run row27477Orientation.signs 2 0x92645471) = box27477_5_gram8_run0 :=
  box27477_5_gram8_run0_eq

private def box27477_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram8_run0 0 0 0 7 (64752109805292) false).map Grid.toRows)
private def box27477_5_gram8_left : Option (Grid 12) := box27477_5_gram8_leftRows.map Grid.ofRows
private theorem box27477_5_gram8_left_eq : splitChild? row27477Orientation.signs box27477_5_gram8_run0 0 0 0 7 (64752109805292) false = box27477_5_gram8_left := by decide +kernel

private def box27477_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram8_run0 0 0 0 7 (64752109805292) true).map Grid.toRows)
private def box27477_5_gram8_right : Option (Grid 12) := box27477_5_gram8_rightRows.map Grid.ofRows
private theorem box27477_5_gram8_right_eq : splitChild? row27477Orientation.signs box27477_5_gram8_run0 0 0 0 7 (64752109805292) true = box27477_5_gram8_right := by decide +kernel

private def box27477_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926496709270427021702130762032109764425192316021967076402130762060944071327091707310))).map Grid.toRows)
private def box27477_5_gram9_run0 : Option (Grid 12) := box27477_5_gram9_run0Rows.map Grid.ofRows
private theorem box27477_5_gram9_run0_eq : (box27477_5_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926496709270427021702130762032109764425192316021967076402130762060944071327091707310)) = box27477_5_gram9_run0 := by decide +kernel

private theorem box27477_5_gram9_run : box27477_5_gram8_left.bind (run row27477Orientation.signs 27 0x907373929072321032979764926496709270427021702130762032109764425192316021967076402130762060944071327091707310) = box27477_5_gram9_run0 :=
  box27477_5_gram9_run0_eq

def box27477_5_gram9 : Tree 12 := .close 27 0x907373929072321032979764926496709270427021702130762032109764425192316021967076402130762060944071327091707310
private theorem box27477_5_gram9_checked : box27477_5_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram9_run (by decide +kernel)

private def box27477_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620))).map Grid.toRows)
private def box27477_5_gram10_run0 : Option (Grid 12) := box27477_5_gram10_run0Rows.map Grid.ofRows
private theorem box27477_5_gram10_run0_eq : (box27477_5_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620)) = box27477_5_gram10_run0 := by decide +kernel

private theorem box27477_5_gram10_run : box27477_5_gram8_right.bind (run row27477Orientation.signs 6 0x709697646072967076407620) = box27477_5_gram10_run0 :=
  box27477_5_gram10_run0_eq

def box27477_5_gram10 : Tree 12 := .close 6 0x709697646072967076407620
private theorem box27477_5_gram10_checked : box27477_5_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram10_run (by decide +kernel)

def box27477_5_gram8 : Tree 12 := .split 2 0x92645471 0 7 (64752109805292) box27477_5_gram9 box27477_5_gram10
private theorem box27477_5_gram8_checked : box27477_5_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27477_5_gram8_run box27477_5_gram8_left_eq box27477_5_gram8_right_eq box27477_5_gram9_checked box27477_5_gram10_checked

def box27477_5_gram6 : Tree 12 := .split 12 0x502196707620321060949670213076206094607296703270 1 7 (-130553305973661) box27477_5_gram7 box27477_5_gram8
private theorem box27477_5_gram6_checked : box27477_5_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_5_gram6_run box27477_5_gram6_left_eq box27477_5_gram6_right_eq box27477_5_gram7_checked box27477_5_gram8_checked

def box27477_5_gram4 : Tree 12 := .split 4 0x9541917454717651 0 7 (49495924616090) box27477_5_gram5 box27477_5_gram6
private theorem box27477_5_gram4_checked : box27477_5_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_5_gram4_run box27477_5_gram4_left_eq box27477_5_gram4_right_eq box27477_5_gram5_checked box27477_5_gram6_checked

def box27477_5_gram2 : Tree 12 := .split 5 0x60213210213032707130 1 7 (-146350322960607) box27477_5_gram3 box27477_5_gram4
private theorem box27477_5_gram2_checked : box27477_5_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_5_gram2_run box27477_5_gram2_left_eq box27477_5_gram2_right_eq box27477_5_gram3_checked box27477_5_gram4_checked

private def box27477_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram1_right.bind (run row27477Orientation.signs 11 0x90646072769096509540607254715071954154707130))).map Grid.toRows)
private def box27477_5_gram11_run0 : Option (Grid 12) := box27477_5_gram11_run0Rows.map Grid.ofRows
private theorem box27477_5_gram11_run0_eq : (box27477_5_gram1_right.bind (run row27477Orientation.signs 11 0x90646072769096509540607254715071954154707130)) = box27477_5_gram11_run0 := by decide +kernel

private theorem box27477_5_gram11_run : box27477_5_gram1_right.bind (run row27477Orientation.signs 11 0x90646072769096509540607254715071954154707130) = box27477_5_gram11_run0 :=
  box27477_5_gram11_run0_eq

def box27477_5_gram11 : Tree 12 := .close 11 0x90646072769096509540607254715071954154707130
private theorem box27477_5_gram11_checked : box27477_5_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram11_run (by decide +kernel)

def box27477_5_gram1 : Tree 12 := .split 2 0x70417621 0 7 (80008294994494) box27477_5_gram2 box27477_5_gram11
private theorem box27477_5_gram1_checked : box27477_5_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_5_gram1_run box27477_5_gram1_left_eq box27477_5_gram1_right_eq box27477_5_gram2_checked box27477_5_gram11_checked

private def box27477_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651))).map Grid.toRows)
private def box27477_5_gram12_run0 : Option (Grid 12) := box27477_5_gram12_run0Rows.map Grid.ofRows
private theorem box27477_5_gram12_run0_eq : (box27477_5_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651)) = box27477_5_gram12_run0 := by decide +kernel

private theorem box27477_5_gram12_run : box27477_5_gram0_right.bind (run row27477Orientation.signs 3 0x609496717651) = box27477_5_gram12_run0 :=
  box27477_5_gram12_run0_eq

private def box27477_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram12_run0 0 0 0 7 (82634677373867) false).map Grid.toRows)
private def box27477_5_gram12_left : Option (Grid 12) := box27477_5_gram12_leftRows.map Grid.ofRows
private theorem box27477_5_gram12_left_eq : splitChild? row27477Orientation.signs box27477_5_gram12_run0 0 0 0 7 (82634677373867) false = box27477_5_gram12_left := by decide +kernel

private def box27477_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram12_run0 0 0 0 7 (82634677373867) true).map Grid.toRows)
private def box27477_5_gram12_right : Option (Grid 12) := box27477_5_gram12_rightRows.map Grid.ofRows
private theorem box27477_5_gram12_right_eq : splitChild? row27477Orientation.signs box27477_5_gram12_run0 0 0 0 7 (82634677373867) true = box27477_5_gram12_right := by decide +kernel

private theorem box27477_5_gram13_run : box27477_5_gram12_left.bind (run row27477Orientation.signs 0 0x0) = box27477_5_gram12_left :=
  run_from_zero row27477Orientation.signs 0 box27477_5_gram12_left

private def box27477_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram12_left 0 0 1 7 (-69132184190017) false).map Grid.toRows)
private def box27477_5_gram13_left : Option (Grid 12) := box27477_5_gram13_leftRows.map Grid.ofRows
private theorem box27477_5_gram13_left_eq : splitChild? row27477Orientation.signs box27477_5_gram12_left 0 0 1 7 (-69132184190017) false = box27477_5_gram13_left := by decide +kernel

private def box27477_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram12_left 0 0 1 7 (-69132184190017) true).map Grid.toRows)
private def box27477_5_gram13_right : Option (Grid 12) := box27477_5_gram13_rightRows.map Grid.ofRows
private theorem box27477_5_gram13_right_eq : splitChild? row27477Orientation.signs box27477_5_gram12_left 0 0 1 7 (-69132184190017) true = box27477_5_gram13_right := by decide +kernel

private def box27477_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram13_left.bind (run row27477Orientation.signs 2 0x96715471))).map Grid.toRows)
private def box27477_5_gram14_run0 : Option (Grid 12) := box27477_5_gram14_run0Rows.map Grid.ofRows
private theorem box27477_5_gram14_run0_eq : (box27477_5_gram13_left.bind (run row27477Orientation.signs 2 0x96715471)) = box27477_5_gram14_run0 := by decide +kernel

private theorem box27477_5_gram14_run : box27477_5_gram13_left.bind (run row27477Orientation.signs 2 0x96715471) = box27477_5_gram14_run0 :=
  box27477_5_gram14_run0_eq

private def box27477_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram14_run0 0 0 0 7 (50809115805776) false).map Grid.toRows)
private def box27477_5_gram14_left : Option (Grid 12) := box27477_5_gram14_leftRows.map Grid.ofRows
private theorem box27477_5_gram14_left_eq : splitChild? row27477Orientation.signs box27477_5_gram14_run0 0 0 0 7 (50809115805776) false = box27477_5_gram14_left := by decide +kernel

private def box27477_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram14_run0 0 0 0 7 (50809115805776) true).map Grid.toRows)
private def box27477_5_gram14_right : Option (Grid 12) := box27477_5_gram14_rightRows.map Grid.ofRows
private theorem box27477_5_gram14_right_eq : splitChild? row27477Orientation.signs box27477_5_gram14_run0 0 0 0 7 (50809115805776) true = box27477_5_gram14_right := by decide +kernel

private def box27477_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram14_left.bind (run row27477Orientation.signs 14 0x71307320321070515021213050979541327091709740713073207310))).map Grid.toRows)
private def box27477_5_gram15_run0 : Option (Grid 12) := box27477_5_gram15_run0Rows.map Grid.ofRows
private theorem box27477_5_gram15_run0_eq : (box27477_5_gram14_left.bind (run row27477Orientation.signs 14 0x71307320321070515021213050979541327091709740713073207310)) = box27477_5_gram15_run0 := by decide +kernel

private theorem box27477_5_gram15_run : box27477_5_gram14_left.bind (run row27477Orientation.signs 14 0x71307320321070515021213050979541327091709740713073207310) = box27477_5_gram15_run0 :=
  box27477_5_gram15_run0_eq

def box27477_5_gram15 : Tree 12 := .close 14 0x71307320321070515021213050979541327091709740713073207310
private theorem box27477_5_gram15_checked : box27477_5_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram15_run (by decide +kernel)

private def box27477_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram14_right.bind (run row27477Orientation.signs 13 0x3210607276402130321060949670213076206094607232707640))).map Grid.toRows)
private def box27477_5_gram16_run0 : Option (Grid 12) := box27477_5_gram16_run0Rows.map Grid.ofRows
private theorem box27477_5_gram16_run0_eq : (box27477_5_gram14_right.bind (run row27477Orientation.signs 13 0x3210607276402130321060949670213076206094607232707640)) = box27477_5_gram16_run0 := by decide +kernel

private theorem box27477_5_gram16_run : box27477_5_gram14_right.bind (run row27477Orientation.signs 13 0x3210607276402130321060949670213076206094607232707640) = box27477_5_gram16_run0 :=
  box27477_5_gram16_run0_eq

private def box27477_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram16_run0 0 0 1 7 (-91944236588366) false).map Grid.toRows)
private def box27477_5_gram16_left : Option (Grid 12) := box27477_5_gram16_leftRows.map Grid.ofRows
private theorem box27477_5_gram16_left_eq : splitChild? row27477Orientation.signs box27477_5_gram16_run0 0 0 1 7 (-91944236588366) false = box27477_5_gram16_left := by decide +kernel

private def box27477_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram16_run0 0 0 1 7 (-91944236588366) true).map Grid.toRows)
private def box27477_5_gram16_right : Option (Grid 12) := box27477_5_gram16_rightRows.map Grid.ofRows
private theorem box27477_5_gram16_right_eq : splitChild? row27477Orientation.signs box27477_5_gram16_run0 0 0 1 7 (-91944236588366) true = box27477_5_gram16_right := by decide +kernel

private def box27477_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram16_left.bind (run row27477Orientation.signs 1 0x4265))).map Grid.toRows)
private def box27477_5_gram17_run0 : Option (Grid 12) := box27477_5_gram17_run0Rows.map Grid.ofRows
private theorem box27477_5_gram17_run0_eq : (box27477_5_gram16_left.bind (run row27477Orientation.signs 1 0x4265)) = box27477_5_gram17_run0 := by decide +kernel

private theorem box27477_5_gram17_run : box27477_5_gram16_left.bind (run row27477Orientation.signs 1 0x4265) = box27477_5_gram17_run0 :=
  box27477_5_gram17_run0_eq

private def box27477_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram17_run0 0 0 0 7 (66721896589821) false).map Grid.toRows)
private def box27477_5_gram17_left : Option (Grid 12) := box27477_5_gram17_leftRows.map Grid.ofRows
private theorem box27477_5_gram17_left_eq : splitChild? row27477Orientation.signs box27477_5_gram17_run0 0 0 0 7 (66721896589821) false = box27477_5_gram17_left := by decide +kernel

private def box27477_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_5_gram17_run0 0 0 0 7 (66721896589821) true).map Grid.toRows)
private def box27477_5_gram17_right : Option (Grid 12) := box27477_5_gram17_rightRows.map Grid.ofRows
private theorem box27477_5_gram17_right_eq : splitChild? row27477Orientation.signs box27477_5_gram17_run0 0 0 0 7 (66721896589821) true = box27477_5_gram17_right := by decide +kernel

private def box27477_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram17_left.bind (run row27477Orientation.signs 29 0x21939163632191302130321090766394617497649264436163216021967043704270764021307620632061206094617440713270917076207310))).map Grid.toRows)
private def box27477_5_gram18_run0 : Option (Grid 12) := box27477_5_gram18_run0Rows.map Grid.ofRows
private theorem box27477_5_gram18_run0_eq : (box27477_5_gram17_left.bind (run row27477Orientation.signs 29 0x21939163632191302130321090766394617497649264436163216021967043704270764021307620632061206094617440713270917076207310)) = box27477_5_gram18_run0 := by decide +kernel

private theorem box27477_5_gram18_run : box27477_5_gram17_left.bind (run row27477Orientation.signs 29 0x21939163632191302130321090766394617497649264436163216021967043704270764021307620632061206094617440713270917076207310) = box27477_5_gram18_run0 :=
  box27477_5_gram18_run0_eq

def box27477_5_gram18 : Tree 12 := .close 29 0x21939163632191302130321090766394617497649264436163216021967043704270764021307620632061206094617440713270917076207310
private theorem box27477_5_gram18_checked : box27477_5_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box27477_5_gram18_run (by decide +kernel)

private def box27477_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27477_5_gram19_run0 : Option (Grid 12) := box27477_5_gram19_run0Rows.map Grid.ofRows
private theorem box27477_5_gram19_run0_eq : (box27477_5_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620)) = box27477_5_gram19_run0 := by decide +kernel

private theorem box27477_5_gram19_run : box27477_5_gram17_right.bind (run row27477Orientation.signs 5 0x70966072967076407620) = box27477_5_gram19_run0 :=
  box27477_5_gram19_run0_eq

def box27477_5_gram19 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27477_5_gram19_checked : box27477_5_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram19_run (by decide +kernel)

def box27477_5_gram17 : Tree 12 := .split 1 0x4265 0 7 (66721896589821) box27477_5_gram18 box27477_5_gram19
private theorem box27477_5_gram17_checked : box27477_5_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27477_5_gram17_run box27477_5_gram17_left_eq box27477_5_gram17_right_eq box27477_5_gram18_checked box27477_5_gram19_checked

private def box27477_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram16_right.bind (run row27477Orientation.signs 10 0x7096976476416021967061747621213032707310))).map Grid.toRows)
private def box27477_5_gram20_run0 : Option (Grid 12) := box27477_5_gram20_run0Rows.map Grid.ofRows
private theorem box27477_5_gram20_run0_eq : (box27477_5_gram16_right.bind (run row27477Orientation.signs 10 0x7096976476416021967061747621213032707310)) = box27477_5_gram20_run0 := by decide +kernel

private theorem box27477_5_gram20_run : box27477_5_gram16_right.bind (run row27477Orientation.signs 10 0x7096976476416021967061747621213032707310) = box27477_5_gram20_run0 :=
  box27477_5_gram20_run0_eq

def box27477_5_gram20 : Tree 12 := .close 10 0x7096976476416021967061747621213032707310
private theorem box27477_5_gram20_checked : box27477_5_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram20_run (by decide +kernel)

def box27477_5_gram16 : Tree 12 := .split 13 0x3210607276402130321060949670213076206094607232707640 1 7 (-91944236588366) box27477_5_gram17 box27477_5_gram20
private theorem box27477_5_gram16_checked : box27477_5_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27477_5_gram16_run box27477_5_gram16_left_eq box27477_5_gram16_right_eq box27477_5_gram17_checked box27477_5_gram20_checked

def box27477_5_gram14 : Tree 12 := .split 2 0x96715471 0 7 (50809115805776) box27477_5_gram15 box27477_5_gram16
private theorem box27477_5_gram14_checked : box27477_5_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_5_gram14_run box27477_5_gram14_left_eq box27477_5_gram14_right_eq box27477_5_gram15_checked box27477_5_gram16_checked

private def box27477_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram13_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_5_gram21_run0 : Option (Grid 12) := box27477_5_gram21_run0Rows.map Grid.ofRows
private theorem box27477_5_gram21_run0_eq : (box27477_5_gram13_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_5_gram21_run0 := by decide +kernel

private theorem box27477_5_gram21_run : box27477_5_gram13_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_5_gram21_run0 :=
  box27477_5_gram21_run0_eq

def box27477_5_gram21 : Tree 12 := .close 2 0x60545471
private theorem box27477_5_gram21_checked : box27477_5_gram21.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram21_run (by decide +kernel)

def box27477_5_gram13 : Tree 12 := .split 0 0x0 1 7 (-69132184190017) box27477_5_gram14 box27477_5_gram21
private theorem box27477_5_gram13_checked : box27477_5_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27477_5_gram13_run box27477_5_gram13_left_eq box27477_5_gram13_right_eq box27477_5_gram14_checked box27477_5_gram21_checked

private def box27477_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_5_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_5_gram22_run0 : Option (Grid 12) := box27477_5_gram22_run0Rows.map Grid.ofRows
private theorem box27477_5_gram22_run0_eq : (box27477_5_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_5_gram22_run0 := by decide +kernel

private theorem box27477_5_gram22_run : box27477_5_gram12_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_5_gram22_run0 :=
  box27477_5_gram22_run0_eq

def box27477_5_gram22 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_5_gram22_checked : box27477_5_gram22.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27477_5_gram22_run (by decide +kernel)

def box27477_5_gram12 : Tree 12 := .split 3 0x609496717651 0 7 (82634677373867) box27477_5_gram13 box27477_5_gram22
private theorem box27477_5_gram12_checked : box27477_5_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_5_gram12_run box27477_5_gram12_left_eq box27477_5_gram12_right_eq box27477_5_gram13_checked box27477_5_gram22_checked

def box27477_5_gram0 : Tree 12 := .split 11 0x32102165652121656521216565212165652121509140 1 7 (-114756288986715) box27477_5_gram1 box27477_5_gram12
private theorem box27477_5_gram0_checked : box27477_5_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_5_start = true :=
  Tree.checkToFrom_split_eq box27477_5_gram0_run box27477_5_gram0_left_eq box27477_5_gram0_right_eq box27477_5_gram1_checked box27477_5_gram12_checked

def box27477_5 : CoherenceTree 12 := .box box27477_5_gram0

theorem box27477_5_checked : box27477_5.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27477_5_gram0)
    box27477_5_start_eq box27477_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
