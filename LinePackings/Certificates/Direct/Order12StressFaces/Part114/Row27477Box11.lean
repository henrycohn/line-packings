module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27477_11_start : Option (Grid 12) := box27477_11_startRows.map Grid.ofRows
private theorem box27477_11_start_eq : (some (angleStart row27477Pattern row27477Cuts (207851678114774, 208221114021707))) = box27477_11_start := by decide +kernel

private def box27477_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_start.bind (run row27477Orientation.signs 9 0x605250616521602150212165635165212150))).map Grid.toRows)
private def box27477_11_gram0_run0 : Option (Grid 12) := box27477_11_gram0_run0Rows.map Grid.ofRows
private theorem box27477_11_gram0_run0_eq : (box27477_11_start.bind (run row27477Orientation.signs 9 0x605250616521602150212165635165212150)) = box27477_11_gram0_run0 := by decide +kernel

private theorem box27477_11_gram0_run : box27477_11_start.bind (run row27477Orientation.signs 9 0x605250616521602150212165635165212150) = box27477_11_gram0_run0 :=
  box27477_11_gram0_run0_eq

private def box27477_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram0_run0 0 0 0 7 (104090658646029) false).map Grid.toRows)
private def box27477_11_gram0_left : Option (Grid 12) := box27477_11_gram0_leftRows.map Grid.ofRows
private theorem box27477_11_gram0_left_eq : splitChild? row27477Orientation.signs box27477_11_gram0_run0 0 0 0 7 (104090658646029) false = box27477_11_gram0_left := by decide +kernel

private def box27477_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram0_run0 0 0 0 7 (104090658646029) true).map Grid.toRows)
private def box27477_11_gram0_right : Option (Grid 12) := box27477_11_gram0_rightRows.map Grid.ofRows
private theorem box27477_11_gram0_right_eq : splitChild? row27477Orientation.signs box27477_11_gram0_run0 0 0 0 7 (104090658646029) true = box27477_11_gram0_right := by decide +kernel

private theorem box27477_11_gram1_run : box27477_11_gram0_left.bind (run row27477Orientation.signs 0 0x0) = box27477_11_gram0_left :=
  run_from_zero row27477Orientation.signs 0 box27477_11_gram0_left

private def box27477_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram0_left 0 0 1 7 (-110158163584335) false).map Grid.toRows)
private def box27477_11_gram1_left : Option (Grid 12) := box27477_11_gram1_leftRows.map Grid.ofRows
private theorem box27477_11_gram1_left_eq : splitChild? row27477Orientation.signs box27477_11_gram0_left 0 0 1 7 (-110158163584335) false = box27477_11_gram1_left := by decide +kernel

private def box27477_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram0_left 0 0 1 7 (-110158163584335) true).map Grid.toRows)
private def box27477_11_gram1_right : Option (Grid 12) := box27477_11_gram1_rightRows.map Grid.ofRows
private theorem box27477_11_gram1_right_eq : splitChild? row27477Orientation.signs box27477_11_gram0_left 0 0 1 7 (-110158163584335) true = box27477_11_gram1_right := by decide +kernel

private def box27477_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram1_left.bind (run row27477Orientation.signs 4 0x7653762163507310))).map Grid.toRows)
private def box27477_11_gram2_run0 : Option (Grid 12) := box27477_11_gram2_run0Rows.map Grid.ofRows
private theorem box27477_11_gram2_run0_eq : (box27477_11_gram1_left.bind (run row27477Orientation.signs 4 0x7653762163507310)) = box27477_11_gram2_run0 := by decide +kernel

private theorem box27477_11_gram2_run : box27477_11_gram1_left.bind (run row27477Orientation.signs 4 0x7653762163507310) = box27477_11_gram2_run0 :=
  box27477_11_gram2_run0_eq

private def box27477_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram2_run0 0 0 0 7 (64793314525563) false).map Grid.toRows)
private def box27477_11_gram2_left : Option (Grid 12) := box27477_11_gram2_leftRows.map Grid.ofRows
private theorem box27477_11_gram2_left_eq : splitChild? row27477Orientation.signs box27477_11_gram2_run0 0 0 0 7 (64793314525563) false = box27477_11_gram2_left := by decide +kernel

private def box27477_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram2_run0 0 0 0 7 (64793314525563) true).map Grid.toRows)
private def box27477_11_gram2_right : Option (Grid 12) := box27477_11_gram2_rightRows.map Grid.ofRows
private theorem box27477_11_gram2_right_eq : splitChild? row27477Orientation.signs box27477_11_gram2_run0 0 0 0 7 (64793314525563) true = box27477_11_gram2_right := by decide +kernel

private def box27477_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram2_left.bind (run row27477Orientation.signs 15 0x954153215021967032109173507321307320321021303210547132707130))).map Grid.toRows)
private def box27477_11_gram3_run0 : Option (Grid 12) := box27477_11_gram3_run0Rows.map Grid.ofRows
private theorem box27477_11_gram3_run0_eq : (box27477_11_gram2_left.bind (run row27477Orientation.signs 15 0x954153215021967032109173507321307320321021303210547132707130)) = box27477_11_gram3_run0 := by decide +kernel

private theorem box27477_11_gram3_run : box27477_11_gram2_left.bind (run row27477Orientation.signs 15 0x954153215021967032109173507321307320321021303210547132707130) = box27477_11_gram3_run0 :=
  box27477_11_gram3_run0_eq

private def box27477_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram3_run0 0 0 1 7 (-136600786642794) false).map Grid.toRows)
private def box27477_11_gram3_left : Option (Grid 12) := box27477_11_gram3_leftRows.map Grid.ofRows
private theorem box27477_11_gram3_left_eq : splitChild? row27477Orientation.signs box27477_11_gram3_run0 0 0 1 7 (-136600786642794) false = box27477_11_gram3_left := by decide +kernel

private def box27477_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram3_run0 0 0 1 7 (-136600786642794) true).map Grid.toRows)
private def box27477_11_gram3_right : Option (Grid 12) := box27477_11_gram3_rightRows.map Grid.ofRows
private theorem box27477_11_gram3_right_eq : splitChild? row27477Orientation.signs box27477_11_gram3_run0 0 0 1 7 (-136600786642794) true = box27477_11_gram3_right := by decide +kernel

private def box27477_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram3_left.bind (run row27477Orientation.signs 29 0x92656593957392735273956396539253732163215321954021303210639761749764926496739573527321737653637263525471327176217321))).map Grid.toRows)
private def box27477_11_gram4_run0 : Option (Grid 12) := box27477_11_gram4_run0Rows.map Grid.ofRows
private theorem box27477_11_gram4_run0_eq : (box27477_11_gram3_left.bind (run row27477Orientation.signs 29 0x92656593957392735273956396539253732163215321954021303210639761749764926496739573527321737653637263525471327176217321)) = box27477_11_gram4_run0 := by decide +kernel

private theorem box27477_11_gram4_run : box27477_11_gram3_left.bind (run row27477Orientation.signs 29 0x92656593957392735273956396539253732163215321954021303210639761749764926496739573527321737653637263525471327176217321) = box27477_11_gram4_run0 :=
  box27477_11_gram4_run0_eq

def box27477_11_gram4 : Tree 12 := .close 29 0x92656593957392735273956396539253732163215321954021303210639761749764926496739573527321737653637263525471327176217321
private theorem box27477_11_gram4_checked : box27477_11_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram4_run (by decide +kernel)

private def box27477_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram3_right.bind (run row27477Orientation.signs 4 0x9264954042655471))).map Grid.toRows)
private def box27477_11_gram5_run0 : Option (Grid 12) := box27477_11_gram5_run0Rows.map Grid.ofRows
private theorem box27477_11_gram5_run0_eq : (box27477_11_gram3_right.bind (run row27477Orientation.signs 4 0x9264954042655471)) = box27477_11_gram5_run0 := by decide +kernel

private theorem box27477_11_gram5_run : box27477_11_gram3_right.bind (run row27477Orientation.signs 4 0x9264954042655471) = box27477_11_gram5_run0 :=
  box27477_11_gram5_run0_eq

private def box27477_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram5_run0 0 0 0 7 (45144642465330) false).map Grid.toRows)
private def box27477_11_gram5_left : Option (Grid 12) := box27477_11_gram5_leftRows.map Grid.ofRows
private theorem box27477_11_gram5_left_eq : splitChild? row27477Orientation.signs box27477_11_gram5_run0 0 0 0 7 (45144642465330) false = box27477_11_gram5_left := by decide +kernel

private def box27477_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram5_run0 0 0 0 7 (45144642465330) true).map Grid.toRows)
private def box27477_11_gram5_right : Option (Grid 12) := box27477_11_gram5_rightRows.map Grid.ofRows
private theorem box27477_11_gram5_right_eq : splitChild? row27477Orientation.signs box27477_11_gram5_run0 0 0 0 7 (45144642465330) true = box27477_11_gram5_right := by decide +kernel

private def box27477_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram5_left.bind (run row27477Orientation.signs 26 0x91636192916291329261963163219170213061206394609492739173907392537053407170315370437032707350974071307320))).map Grid.toRows)
private def box27477_11_gram6_run0 : Option (Grid 12) := box27477_11_gram6_run0Rows.map Grid.ofRows
private theorem box27477_11_gram6_run0_eq : (box27477_11_gram5_left.bind (run row27477Orientation.signs 26 0x91636192916291329261963163219170213061206394609492739173907392537053407170315370437032707350974071307320)) = box27477_11_gram6_run0 := by decide +kernel

private theorem box27477_11_gram6_run : box27477_11_gram5_left.bind (run row27477Orientation.signs 26 0x91636192916291329261963163219170213061206394609492739173907392537053407170315370437032707350974071307320) = box27477_11_gram6_run0 :=
  box27477_11_gram6_run0_eq

def box27477_11_gram6 : Tree 12 := .close 26 0x91636192916291329261963163219170213061206394609492739173907392537053407170315370437032707350974071307320
private theorem box27477_11_gram6_checked : box27477_11_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram6_run (by decide +kernel)

private def box27477_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram5_right.bind (run row27477Orientation.signs 9 0x321050214350213032102130507353213270))).map Grid.toRows)
private def box27477_11_gram7_run0 : Option (Grid 12) := box27477_11_gram7_run0Rows.map Grid.ofRows
private theorem box27477_11_gram7_run0_eq : (box27477_11_gram5_right.bind (run row27477Orientation.signs 9 0x321050214350213032102130507353213270)) = box27477_11_gram7_run0 := by decide +kernel

private theorem box27477_11_gram7_run : box27477_11_gram5_right.bind (run row27477Orientation.signs 9 0x321050214350213032102130507353213270) = box27477_11_gram7_run0 :=
  box27477_11_gram7_run0_eq

private def box27477_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram7_run0 0 0 1 7 (-123379475113565) false).map Grid.toRows)
private def box27477_11_gram7_left : Option (Grid 12) := box27477_11_gram7_leftRows.map Grid.ofRows
private theorem box27477_11_gram7_left_eq : splitChild? row27477Orientation.signs box27477_11_gram7_run0 0 0 1 7 (-123379475113565) false = box27477_11_gram7_left := by decide +kernel

private def box27477_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram7_run0 0 0 1 7 (-123379475113565) true).map Grid.toRows)
private def box27477_11_gram7_right : Option (Grid 12) := box27477_11_gram7_rightRows.map Grid.ofRows
private theorem box27477_11_gram7_right_eq : splitChild? row27477Orientation.signs box27477_11_gram7_run0 0 0 1 7 (-123379475113565) true = box27477_11_gram7_right := by decide +kernel

private def box27477_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram7_left.bind (run row27477Orientation.signs 32 0x2196619491749673927373929732763291329175639492649273427043509540976492649653425140515341403163214350954063946174957350737653637254714371427176217321))).map Grid.toRows)
private def box27477_11_gram8_run0 : Option (Grid 12) := box27477_11_gram8_run0Rows.map Grid.ofRows
private theorem box27477_11_gram8_run0_eq : (box27477_11_gram7_left.bind (run row27477Orientation.signs 32 0x2196619491749673927373929732763291329175639492649273427043509540976492649653425140515341403163214350954063946174957350737653637254714371427176217321)) = box27477_11_gram8_run0 := by decide +kernel

private def box27477_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram8_run0.bind (run row27477Orientation.signs 5 0x21966194917496739273))).map Grid.toRows)
private def box27477_11_gram8_run32 : Option (Grid 12) := box27477_11_gram8_run32Rows.map Grid.ofRows
private theorem box27477_11_gram8_run32_eq : (box27477_11_gram8_run0.bind (run row27477Orientation.signs 5 0x21966194917496739273)) = box27477_11_gram8_run32 := by decide +kernel

private theorem box27477_11_gram8_run : box27477_11_gram7_left.bind (run row27477Orientation.signs 37 0x2196619491749673927373929732763291329175639492649273427043509540976492649653425140515341403163214350954063946174957350737653637254714371427176217321) = box27477_11_gram8_run32 :=
  run_from_eq row27477Orientation.signs 32 5 0x2196619491749673927373929732763291329175639492649273427043509540976492649653425140515341403163214350954063946174957350737653637254714371427176217321 box27477_11_gram8_run0_eq (box27477_11_gram8_run32_eq)

def box27477_11_gram8 : Tree 12 := .close 37 0x2196619491749673927373929732763291329175639492649273427043509540976492649653425140515341403163214350954063946174957350737653637254714371427176217321
private theorem box27477_11_gram8_checked : box27477_11_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram8_run (by decide +kernel)

private def box27477_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram7_right.bind (run row27477Orientation.signs 32 0x91649673976391637392973276329132326176416321612063959175609491746174976492649653925390539532652163214270764095407620612063946094617492647653425140516321602173504350531052105471437142715071))).map Grid.toRows)
private def box27477_11_gram9_run0 : Option (Grid 12) := box27477_11_gram9_run0Rows.map Grid.ofRows
private theorem box27477_11_gram9_run0_eq : (box27477_11_gram7_right.bind (run row27477Orientation.signs 32 0x91649673976391637392973276329132326176416321612063959175609491746174976492649653925390539532652163214270764095407620612063946094617492647653425140516321602173504350531052105471437142715071)) = box27477_11_gram9_run0 := by decide +kernel

private def box27477_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram9_run0.bind (run row27477Orientation.signs 15 0x916496739763916373929732763291323261764163216120639591756094))).map Grid.toRows)
private def box27477_11_gram9_run32 : Option (Grid 12) := box27477_11_gram9_run32Rows.map Grid.ofRows
private theorem box27477_11_gram9_run32_eq : (box27477_11_gram9_run0.bind (run row27477Orientation.signs 15 0x916496739763916373929732763291323261764163216120639591756094)) = box27477_11_gram9_run32 := by decide +kernel

private theorem box27477_11_gram9_run : box27477_11_gram7_right.bind (run row27477Orientation.signs 47 0x91649673976391637392973276329132326176416321612063959175609491746174976492649653925390539532652163214270764095407620612063946094617492647653425140516321602173504350531052105471437142715071) = box27477_11_gram9_run32 :=
  run_from_eq row27477Orientation.signs 32 15 0x91649673976391637392973276329132326176416321612063959175609491746174976492649653925390539532652163214270764095407620612063946094617492647653425140516321602173504350531052105471437142715071 box27477_11_gram9_run0_eq (box27477_11_gram9_run32_eq)

def box27477_11_gram9 : Tree 12 := .close 47 0x91649673976391637392973276329132326176416321612063959175609491746174976492649653925390539532652163214270764095407620612063946094617492647653425140516321602173504350531052105471437142715071
private theorem box27477_11_gram9_checked : box27477_11_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27477_11_gram9_run (by decide +kernel)

def box27477_11_gram7 : Tree 12 := .split 9 0x321050214350213032102130507353213270 1 7 (-123379475113565) box27477_11_gram8 box27477_11_gram9
private theorem box27477_11_gram7_checked : box27477_11_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27477_11_gram7_run box27477_11_gram7_left_eq box27477_11_gram7_right_eq box27477_11_gram8_checked box27477_11_gram9_checked

def box27477_11_gram5 : Tree 12 := .split 4 0x9264954042655471 0 7 (45144642465330) box27477_11_gram6 box27477_11_gram7
private theorem box27477_11_gram5_checked : box27477_11_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27477_11_gram5_run box27477_11_gram5_left_eq box27477_11_gram5_right_eq box27477_11_gram6_checked box27477_11_gram7_checked

def box27477_11_gram3 : Tree 12 := .split 15 0x954153215021967032109173507321307320321021303210547132707130 1 7 (-136600786642794) box27477_11_gram4 box27477_11_gram5
private theorem box27477_11_gram3_checked : box27477_11_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27477_11_gram3_run box27477_11_gram3_left_eq box27477_11_gram3_right_eq box27477_11_gram4_checked box27477_11_gram5_checked

private def box27477_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram2_right.bind (run row27477Orientation.signs 10 0x6394967043506072506160945471437196707130))).map Grid.toRows)
private def box27477_11_gram10_run0 : Option (Grid 12) := box27477_11_gram10_run0Rows.map Grid.ofRows
private theorem box27477_11_gram10_run0_eq : (box27477_11_gram2_right.bind (run row27477Orientation.signs 10 0x6394967043506072506160945471437196707130)) = box27477_11_gram10_run0 := by decide +kernel

private theorem box27477_11_gram10_run : box27477_11_gram2_right.bind (run row27477Orientation.signs 10 0x6394967043506072506160945471437196707130) = box27477_11_gram10_run0 :=
  box27477_11_gram10_run0_eq

private def box27477_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram10_run0 0 0 0 7 (84441986585796) false).map Grid.toRows)
private def box27477_11_gram10_left : Option (Grid 12) := box27477_11_gram10_leftRows.map Grid.ofRows
private theorem box27477_11_gram10_left_eq : splitChild? row27477Orientation.signs box27477_11_gram10_run0 0 0 0 7 (84441986585796) false = box27477_11_gram10_left := by decide +kernel

private def box27477_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram10_run0 0 0 0 7 (84441986585796) true).map Grid.toRows)
private def box27477_11_gram10_right : Option (Grid 12) := box27477_11_gram10_rightRows.map Grid.ofRows
private theorem box27477_11_gram10_right_eq : splitChild? row27477Orientation.signs box27477_11_gram10_run0 0 0 0 7 (84441986585796) true = box27477_11_gram10_right := by decide +kernel

private def box27477_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram10_left.bind (run row27477Orientation.signs 18 0x216561749764607276407620609490739764967076407620609497649670713076207310))).map Grid.toRows)
private def box27477_11_gram11_run0 : Option (Grid 12) := box27477_11_gram11_run0Rows.map Grid.ofRows
private theorem box27477_11_gram11_run0_eq : (box27477_11_gram10_left.bind (run row27477Orientation.signs 18 0x216561749764607276407620609490739764967076407620609497649670713076207310)) = box27477_11_gram11_run0 := by decide +kernel

private theorem box27477_11_gram11_run : box27477_11_gram10_left.bind (run row27477Orientation.signs 18 0x216561749764607276407620609490739764967076407620609497649670713076207310) = box27477_11_gram11_run0 :=
  box27477_11_gram11_run0_eq

private def box27477_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram11_run0 0 0 1 7 (-123246069607479) false).map Grid.toRows)
private def box27477_11_gram11_left : Option (Grid 12) := box27477_11_gram11_leftRows.map Grid.ofRows
private theorem box27477_11_gram11_left_eq : splitChild? row27477Orientation.signs box27477_11_gram11_run0 0 0 1 7 (-123246069607479) false = box27477_11_gram11_left := by decide +kernel

private def box27477_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram11_run0 0 0 1 7 (-123246069607479) true).map Grid.toRows)
private def box27477_11_gram11_right : Option (Grid 12) := box27477_11_gram11_rightRows.map Grid.ofRows
private theorem box27477_11_gram11_right_eq : splitChild? row27477Orientation.signs box27477_11_gram11_run0 0 0 1 7 (-123246069607479) true = box27477_11_gram11_right := by decide +kernel

private def box27477_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram11_left.bind (run row27477Orientation.signs 5 0x70966094907376207310))).map Grid.toRows)
private def box27477_11_gram12_run0 : Option (Grid 12) := box27477_11_gram12_run0Rows.map Grid.ofRows
private theorem box27477_11_gram12_run0_eq : (box27477_11_gram11_left.bind (run row27477Orientation.signs 5 0x70966094907376207310)) = box27477_11_gram12_run0 := by decide +kernel

private theorem box27477_11_gram12_run : box27477_11_gram11_left.bind (run row27477Orientation.signs 5 0x70966094907376207310) = box27477_11_gram12_run0 :=
  box27477_11_gram12_run0_eq

def box27477_11_gram12 : Tree 12 := .close 5 0x70966094907376207310
private theorem box27477_11_gram12_checked : box27477_11_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram12_run (by decide +kernel)

private def box27477_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram11_right.bind (run row27477Orientation.signs 32 0x6593956396536372327195415341652176907390967097604350764095409130213076203210639732976094617497645093907396729072607250619541534140319270435076409540762021656094917461749764926450614251954140316521502143507640762042652165609461749073547143715061652150217620))).map Grid.toRows)
private def box27477_11_gram13_run0 : Option (Grid 12) := box27477_11_gram13_run0Rows.map Grid.ofRows
private theorem box27477_11_gram13_run0_eq : (box27477_11_gram11_right.bind (run row27477Orientation.signs 32 0x6593956396536372327195415341652176907390967097604350764095409130213076203210639732976094617497645093907396729072607250619541534140319270435076409540762021656094917461749764926450614251954140316521502143507640762042652165609461749073547143715061652150217620)) = box27477_11_gram13_run0 := by decide +kernel

private def box27477_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram13_run0.bind (run row27477Orientation.signs 32 0x65939563965363723271954153416521769073909670976043507640954091302130762032106397329760946174976450939073967290726072506195415341))).map Grid.toRows)
private def box27477_11_gram13_run32 : Option (Grid 12) := box27477_11_gram13_run32Rows.map Grid.ofRows
private theorem box27477_11_gram13_run32_eq : (box27477_11_gram13_run0.bind (run row27477Orientation.signs 32 0x65939563965363723271954153416521769073909670976043507640954091302130762032106397329760946174976450939073967290726072506195415341)) = box27477_11_gram13_run32 := by decide +kernel

private theorem box27477_11_gram13_run : box27477_11_gram11_right.bind (run row27477Orientation.signs 64 0x6593956396536372327195415341652176907390967097604350764095409130213076203210639732976094617497645093907396729072607250619541534140319270435076409540762021656094917461749764926450614251954140316521502143507640762042652165609461749073547143715061652150217620) = box27477_11_gram13_run32 :=
  run_from_eq row27477Orientation.signs 32 32 0x6593956396536372327195415341652176907390967097604350764095409130213076203210639732976094617497645093907396729072607250619541534140319270435076409540762021656094917461749764926450614251954140316521502143507640762042652165609461749073547143715061652150217620 box27477_11_gram13_run0_eq (box27477_11_gram13_run32_eq)

def box27477_11_gram13 : Tree 12 := .close 64 0x6593956396536372327195415341652176907390967097604350764095409130213076203210639732976094617497645093907396729072607250619541534140319270435076409540762021656094917461749764926450614251954140316521502143507640762042652165609461749073547143715061652150217620
private theorem box27477_11_gram13_checked : box27477_11_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27477_11_gram13_run (by decide +kernel)

def box27477_11_gram11 : Tree 12 := .split 18 0x216561749764607276407620609490739764967076407620609497649670713076207310 1 7 (-123246069607479) box27477_11_gram12 box27477_11_gram13
private theorem box27477_11_gram11_checked : box27477_11_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27477_11_gram11_run box27477_11_gram11_left_eq box27477_11_gram11_right_eq box27477_11_gram12_checked box27477_11_gram13_checked

private def box27477_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram10_right.bind (run row27477Orientation.signs 10 0x6193917397636372967032707640713076207310))).map Grid.toRows)
private def box27477_11_gram14_run0 : Option (Grid 12) := box27477_11_gram14_run0Rows.map Grid.ofRows
private theorem box27477_11_gram14_run0_eq : (box27477_11_gram10_right.bind (run row27477Orientation.signs 10 0x6193917397636372967032707640713076207310)) = box27477_11_gram14_run0 := by decide +kernel

private theorem box27477_11_gram14_run : box27477_11_gram10_right.bind (run row27477Orientation.signs 10 0x6193917397636372967032707640713076207310) = box27477_11_gram14_run0 :=
  box27477_11_gram14_run0_eq

def box27477_11_gram14 : Tree 12 := .close 10 0x6193917397636372967032707640713076207310
private theorem box27477_11_gram14_checked : box27477_11_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_11_gram14_run (by decide +kernel)

def box27477_11_gram10 : Tree 12 := .split 10 0x6394967043506072506160945471437196707130 0 7 (84441986585796) box27477_11_gram11 box27477_11_gram14
private theorem box27477_11_gram10_checked : box27477_11_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_11_gram10_run box27477_11_gram10_left_eq box27477_11_gram10_right_eq box27477_11_gram11_checked box27477_11_gram14_checked

def box27477_11_gram2 : Tree 12 := .split 4 0x7653762163507310 0 7 (64793314525563) box27477_11_gram3 box27477_11_gram10
private theorem box27477_11_gram2_checked : box27477_11_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_11_gram2_run box27477_11_gram2_left_eq box27477_11_gram2_right_eq box27477_11_gram3_checked box27477_11_gram10_checked

private def box27477_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram1_right.bind (run row27477Orientation.signs 16 0x2165617476516174765165216094617471649671765176412165917461747651))).map Grid.toRows)
private def box27477_11_gram15_run0 : Option (Grid 12) := box27477_11_gram15_run0Rows.map Grid.ofRows
private theorem box27477_11_gram15_run0_eq : (box27477_11_gram1_right.bind (run row27477Orientation.signs 16 0x2165617476516174765165216094617471649671765176412165917461747651)) = box27477_11_gram15_run0 := by decide +kernel

private theorem box27477_11_gram15_run : box27477_11_gram1_right.bind (run row27477Orientation.signs 16 0x2165617476516174765165216094617471649671765176412165917461747651) = box27477_11_gram15_run0 :=
  box27477_11_gram15_run0_eq

private def box27477_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram15_run0 0 0 0 7 (65471065474617) false).map Grid.toRows)
private def box27477_11_gram15_left : Option (Grid 12) := box27477_11_gram15_leftRows.map Grid.ofRows
private theorem box27477_11_gram15_left_eq : splitChild? row27477Orientation.signs box27477_11_gram15_run0 0 0 0 7 (65471065474617) false = box27477_11_gram15_left := by decide +kernel

private def box27477_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram15_run0 0 0 0 7 (65471065474617) true).map Grid.toRows)
private def box27477_11_gram15_right : Option (Grid 12) := box27477_11_gram15_rightRows.map Grid.ofRows
private theorem box27477_11_gram15_right_eq : splitChild? row27477Orientation.signs box27477_11_gram15_run0 0 0 0 7 (65471065474617) true = box27477_11_gram15_right := by decide +kernel

private def box27477_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram15_left.bind (run row27477Orientation.signs 32 0x763273613261764176217130213073206120731032106395329560946174926490646593905342517051405195417621652163215021957054707130213073207310531052103210639763954265617497649164706254715071405195419631762163215021327091707130213073207310321063956174507370625471954196317621652163215321602132709170954071302130732073103210617470625471546152615061765195416021502132707130213073207310321021656174706263525471765165216021327073103210))).map Grid.toRows)
private def box27477_11_gram16_run0 : Option (Grid 12) := box27477_11_gram16_run0Rows.map Grid.ofRows
private theorem box27477_11_gram16_run0_eq : (box27477_11_gram15_left.bind (run row27477Orientation.signs 32 0x763273613261764176217130213073206120731032106395329560946174926490646593905342517051405195417621652163215021957054707130213073207310531052103210639763954265617497649164706254715071405195419631762163215021327091707130213073207310321063956174507370625471954196317621652163215321602132709170954071302130732073103210617470625471546152615061765195416021502132707130213073207310321021656174706263525471765165216021327073103210)) = box27477_11_gram16_run0 := by decide +kernel

private def box27477_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram16_run0.bind (run row27477Orientation.signs 32 0x7632736132617641762171302130732061207310321063953295609461749264906465939053425170514051954176216521632150219570547071302130732073105310521032106397639542656174976491647062547150714051954196317621632150213270917071302130732073103210639561745073706254719541963176216521632153216021327091709540))).map Grid.toRows)
private def box27477_11_gram16_run32 : Option (Grid 12) := box27477_11_gram16_run32Rows.map Grid.ofRows
private theorem box27477_11_gram16_run32_eq : (box27477_11_gram16_run0.bind (run row27477Orientation.signs 32 0x7632736132617641762171302130732061207310321063953295609461749264906465939053425170514051954176216521632150219570547071302130732073105310521032106397639542656174976491647062547150714051954196317621632150213270917071302130732073103210639561745073706254719541963176216521632153216021327091709540)) = box27477_11_gram16_run32 := by decide +kernel

private def box27477_11_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram16_run32.bind (run row27477Orientation.signs 32 0x76327361326176417621713021307320612073103210639532956094617492649064659390534251705140519541762165216321502195705470713021307320731053105210321063976395426561749764))).map Grid.toRows)
private def box27477_11_gram16_run64 : Option (Grid 12) := box27477_11_gram16_run64Rows.map Grid.ofRows
private theorem box27477_11_gram16_run64_eq : (box27477_11_gram16_run32.bind (run row27477Orientation.signs 32 0x76327361326176417621713021307320612073103210639532956094617492649064659390534251705140519541762165216321502195705470713021307320731053105210321063976395426561749764)) = box27477_11_gram16_run64 := by decide +kernel

private def box27477_11_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram16_run64.bind (run row27477Orientation.signs 9 0x763273613261764176217130213073206120))).map Grid.toRows)
private def box27477_11_gram16_run96 : Option (Grid 12) := box27477_11_gram16_run96Rows.map Grid.ofRows
private theorem box27477_11_gram16_run96_eq : (box27477_11_gram16_run64.bind (run row27477Orientation.signs 9 0x763273613261764176217130213073206120)) = box27477_11_gram16_run96 := by decide +kernel

private theorem box27477_11_gram16_run : box27477_11_gram15_left.bind (run row27477Orientation.signs 105 0x763273613261764176217130213073206120731032106395329560946174926490646593905342517051405195417621652163215021957054707130213073207310531052103210639763954265617497649164706254715071405195419631762163215021327091707130213073207310321063956174507370625471954196317621652163215321602132709170954071302130732073103210617470625471546152615061765195416021502132707130213073207310321021656174706263525471765165216021327073103210) = box27477_11_gram16_run96 :=
  run_from_eq row27477Orientation.signs 32 73 0x763273613261764176217130213073206120731032106395329560946174926490646593905342517051405195417621652163215021957054707130213073207310531052103210639763954265617497649164706254715071405195419631762163215021327091707130213073207310321063956174507370625471954196317621652163215321602132709170954071302130732073103210617470625471546152615061765195416021502132707130213073207310321021656174706263525471765165216021327073103210 box27477_11_gram16_run0_eq (run_from_eq row27477Orientation.signs 32 41 0x7632736132617641762171302130732061207310321063953295609461749264906465939053425170514051954176216521632150219570547071302130732073105310521032106397639542656174976491647062547150714051954196317621632150213270917071302130732073103210639561745073706254719541963176216521632153216021327091709540 box27477_11_gram16_run32_eq (run_from_eq row27477Orientation.signs 32 9 0x76327361326176417621713021307320612073103210639532956094617492649064659390534251705140519541762165216321502195705470713021307320731053105210321063976395426561749764 box27477_11_gram16_run64_eq (box27477_11_gram16_run96_eq)))

def box27477_11_gram16 : Tree 12 := .close 105 0x763273613261764176217130213073206120731032106395329560946174926490646593905342517051405195417621652163215021957054707130213073207310531052103210639763954265617497649164706254715071405195419631762163215021327091707130213073207310321063956174507370625471954196317621652163215321602132709170954071302130732073103210617470625471546152615061765195416021502132707130213073207310321021656174706263525471765165216021327073103210
private theorem box27477_11_gram16_checked : box27477_11_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram16_run (by decide +kernel)

private def box27477_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram15_right.bind (run row27477Orientation.signs 8 0x50616174765196706174765161747651))).map Grid.toRows)
private def box27477_11_gram17_run0 : Option (Grid 12) := box27477_11_gram17_run0Rows.map Grid.ofRows
private theorem box27477_11_gram17_run0_eq : (box27477_11_gram15_right.bind (run row27477Orientation.signs 8 0x50616174765196706174765161747651)) = box27477_11_gram17_run0 := by decide +kernel

private theorem box27477_11_gram17_run : box27477_11_gram15_right.bind (run row27477Orientation.signs 8 0x50616174765196706174765161747651) = box27477_11_gram17_run0 :=
  box27477_11_gram17_run0_eq

private def box27477_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram17_run0 0 0 1 7 (-88560531962747) false).map Grid.toRows)
private def box27477_11_gram17_left : Option (Grid 12) := box27477_11_gram17_leftRows.map Grid.ofRows
private theorem box27477_11_gram17_left_eq : splitChild? row27477Orientation.signs box27477_11_gram17_run0 0 0 1 7 (-88560531962747) false = box27477_11_gram17_left := by decide +kernel

private def box27477_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_11_gram17_run0 0 0 1 7 (-88560531962747) true).map Grid.toRows)
private def box27477_11_gram17_right : Option (Grid 12) := box27477_11_gram17_rightRows.map Grid.ofRows
private theorem box27477_11_gram17_right_eq : splitChild? row27477Orientation.signs box27477_11_gram17_run0 0 0 1 7 (-88560531962747) true = box27477_11_gram17_right := by decide +kernel

private def box27477_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram17_left.bind (run row27477Orientation.signs 32 0x709660727062769096707620907660949764607270624051769096707620907660949764607270625061405196407640762060946174506140519670762061746072706250617640762060946174405176206072706250617640609440515061609440515471))).map Grid.toRows)
private def box27477_11_gram18_run0 : Option (Grid 12) := box27477_11_gram18_run0Rows.map Grid.ofRows
private theorem box27477_11_gram18_run0_eq : (box27477_11_gram17_left.bind (run row27477Orientation.signs 32 0x709660727062769096707620907660949764607270624051769096707620907660949764607270625061405196407640762060946174506140519670762061746072706250617640762060946174405176206072706250617640609440515061609440515471)) = box27477_11_gram18_run0 := by decide +kernel

private def box27477_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram18_run0.bind (run row27477Orientation.signs 19 0x7096607270627690967076209076609497646072706240517690967076209076609497646072))).map Grid.toRows)
private def box27477_11_gram18_run32 : Option (Grid 12) := box27477_11_gram18_run32Rows.map Grid.ofRows
private theorem box27477_11_gram18_run32_eq : (box27477_11_gram18_run0.bind (run row27477Orientation.signs 19 0x7096607270627690967076209076609497646072706240517690967076209076609497646072)) = box27477_11_gram18_run32 := by decide +kernel

private theorem box27477_11_gram18_run : box27477_11_gram17_left.bind (run row27477Orientation.signs 51 0x709660727062769096707620907660949764607270624051769096707620907660949764607270625061405196407640762060946174506140519670762061746072706250617640762060946174405176206072706250617640609440515061609440515471) = box27477_11_gram18_run32 :=
  run_from_eq row27477Orientation.signs 32 19 0x709660727062769096707620907660949764607270624051769096707620907660949764607270625061405196407640762060946174506140519670762061746072706250617640762060946174405176206072706250617640609440515061609440515471 box27477_11_gram18_run0_eq (box27477_11_gram18_run32_eq)

def box27477_11_gram18 : Tree 12 := .close 51 0x709660727062769096707620907660949764607270624051769096707620907660949764607270625061405196407640762060946174506140519670762061746072706250617640762060946174405176206072706250617640609440515061609440515471
private theorem box27477_11_gram18_checked : box27477_11_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27477_11_gram18_run (by decide +kernel)

private def box27477_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram17_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_11_gram19_run0 : Option (Grid 12) := box27477_11_gram19_run0Rows.map Grid.ofRows
private theorem box27477_11_gram19_run0_eq : (box27477_11_gram17_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_11_gram19_run0 := by decide +kernel

private theorem box27477_11_gram19_run : box27477_11_gram17_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_11_gram19_run0 :=
  box27477_11_gram19_run0_eq

def box27477_11_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_11_gram19_checked : box27477_11_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27477_11_gram19_run (by decide +kernel)

def box27477_11_gram17 : Tree 12 := .split 8 0x50616174765196706174765161747651 1 7 (-88560531962747) box27477_11_gram18 box27477_11_gram19
private theorem box27477_11_gram17_checked : box27477_11_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27477_11_gram17_run box27477_11_gram17_left_eq box27477_11_gram17_right_eq box27477_11_gram18_checked box27477_11_gram19_checked

def box27477_11_gram15 : Tree 12 := .split 16 0x2165617476516174765165216094617471649671765176412165917461747651 0 7 (65471065474617) box27477_11_gram16 box27477_11_gram17
private theorem box27477_11_gram15_checked : box27477_11_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27477_11_gram15_run box27477_11_gram15_left_eq box27477_11_gram15_right_eq box27477_11_gram16_checked box27477_11_gram17_checked

def box27477_11_gram1 : Tree 12 := .split 0 0x0 1 7 (-110158163584335) box27477_11_gram2 box27477_11_gram15
private theorem box27477_11_gram1_checked : box27477_11_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_11_gram1_run box27477_11_gram1_left_eq box27477_11_gram1_right_eq box27477_11_gram2_checked box27477_11_gram15_checked

private def box27477_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_11_gram0_right.bind (run row27477Orientation.signs 9 0x906460727690967060727062765176407130))).map Grid.toRows)
private def box27477_11_gram20_run0 : Option (Grid 12) := box27477_11_gram20_run0Rows.map Grid.ofRows
private theorem box27477_11_gram20_run0_eq : (box27477_11_gram0_right.bind (run row27477Orientation.signs 9 0x906460727690967060727062765176407130)) = box27477_11_gram20_run0 := by decide +kernel

private theorem box27477_11_gram20_run : box27477_11_gram0_right.bind (run row27477Orientation.signs 9 0x906460727690967060727062765176407130) = box27477_11_gram20_run0 :=
  box27477_11_gram20_run0_eq

def box27477_11_gram20 : Tree 12 := .close 9 0x906460727690967060727062765176407130
private theorem box27477_11_gram20_checked : box27477_11_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box27477_11_gram20_run (by decide +kernel)

def box27477_11_gram0 : Tree 12 := .split 9 0x605250616521602150212165635165212150 0 7 (104090658646029) box27477_11_gram1 box27477_11_gram20
private theorem box27477_11_gram0_checked : box27477_11_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_11_start = true :=
  Tree.checkToFrom_split_eq box27477_11_gram0_run box27477_11_gram0_left_eq box27477_11_gram0_right_eq box27477_11_gram1_checked box27477_11_gram20_checked

def box27477_11 : CoherenceTree 12 := .box box27477_11_gram0

theorem box27477_11_checked : box27477_11.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27477_11_gram0)
    box27477_11_start_eq box27477_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
