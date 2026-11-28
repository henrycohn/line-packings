module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27135 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27135_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27135Pattern row27135Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27135_11_start : Option (Grid 12) := box27135_11_startRows.map Grid.ofRows
private theorem box27135_11_start_eq : (some (angleStart row27135Pattern row27135Cuts (207851678114774, 208221114021707))) = box27135_11_start := by decide +kernel

private def box27135_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130))).map Grid.toRows)
private def box27135_11_gram0_run0 : Option (Grid 12) := box27135_11_gram0_run0Rows.map Grid.ofRows
private theorem box27135_11_gram0_run0_eq : (box27135_11_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130)) = box27135_11_gram0_run0 := by decide +kernel

private theorem box27135_11_gram0_run : box27135_11_start.bind (run row27135Orientation.signs 10 0x21303210213032102130321064a9a04390412130) = box27135_11_gram0_run0 :=
  box27135_11_gram0_run0_eq

private def box27135_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram0_run0 0 0 0 9 (-65049273122070) false).map Grid.toRows)
private def box27135_11_gram0_left : Option (Grid 12) := box27135_11_gram0_leftRows.map Grid.ofRows
private theorem box27135_11_gram0_left_eq : splitChild? row27135Orientation.signs box27135_11_gram0_run0 0 0 0 9 (-65049273122070) false = box27135_11_gram0_left := by decide +kernel

private def box27135_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram0_run0 0 0 0 9 (-65049273122070) true).map Grid.toRows)
private def box27135_11_gram0_right : Option (Grid 12) := box27135_11_gram0_rightRows.map Grid.ofRows
private theorem box27135_11_gram0_right_eq : splitChild? row27135Orientation.signs box27135_11_gram0_run0 0 0 0 9 (-65049273122070) true = box27135_11_gram0_right := by decide +kernel

private theorem box27135_11_gram1_run : box27135_11_gram0_left.bind (run row27135Orientation.signs 0 0x0) = box27135_11_gram0_left :=
  run_from_zero row27135Orientation.signs 0 box27135_11_gram0_left

private def box27135_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram0_left 0 0 4 6 (-101517968705587) false).map Grid.toRows)
private def box27135_11_gram1_left : Option (Grid 12) := box27135_11_gram1_leftRows.map Grid.ofRows
private theorem box27135_11_gram1_left_eq : splitChild? row27135Orientation.signs box27135_11_gram0_left 0 0 4 6 (-101517968705587) false = box27135_11_gram1_left := by decide +kernel

private def box27135_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram0_left 0 0 4 6 (-101517968705587) true).map Grid.toRows)
private def box27135_11_gram1_right : Option (Grid 12) := box27135_11_gram1_rightRows.map Grid.ofRows
private theorem box27135_11_gram1_right_eq : splitChild? row27135Orientation.signs box27135_11_gram0_left 0 0 4 6 (-101517968705587) true = box27135_11_gram1_right := by decide +kernel

private def box27135_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694))).map Grid.toRows)
private def box27135_11_gram2_run0 : Option (Grid 12) := box27135_11_gram2_run0Rows.map Grid.ofRows
private theorem box27135_11_gram2_run0_eq : (box27135_11_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694)) = box27135_11_gram2_run0 := by decide +kernel

private theorem box27135_11_gram2_run : box27135_11_gram1_left.bind (run row27135Orientation.signs 10 0x43213240214042a6429664a992a6a69464a9a694) = box27135_11_gram2_run0 :=
  box27135_11_gram2_run0_eq

def box27135_11_gram2 : Tree 12 := .close 10 0x43213240214042a6429664a992a6a69464a9a694
private theorem box27135_11_gram2_checked : box27135_11_gram2.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram2_run (by decide +kernel)

private theorem box27135_11_gram3_run : box27135_11_gram1_right.bind (run row27135Orientation.signs 0 0x0) = box27135_11_gram1_right :=
  run_from_zero row27135Orientation.signs 0 box27135_11_gram1_right

private def box27135_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram1_right 0 0 0 9 (-114286575445164) false).map Grid.toRows)
private def box27135_11_gram3_left : Option (Grid 12) := box27135_11_gram3_leftRows.map Grid.ofRows
private theorem box27135_11_gram3_left_eq : splitChild? row27135Orientation.signs box27135_11_gram1_right 0 0 0 9 (-114286575445164) false = box27135_11_gram3_left := by decide +kernel

private def box27135_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram1_right 0 0 0 9 (-114286575445164) true).map Grid.toRows)
private def box27135_11_gram3_right : Option (Grid 12) := box27135_11_gram3_rightRows.map Grid.ofRows
private theorem box27135_11_gram3_right_eq : splitChild? row27135Orientation.signs box27135_11_gram1_right 0 0 0 9 (-114286575445164) true = box27135_11_gram3_right := by decide +kernel

private def box27135_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram3_left.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_11_gram4_run0 : Option (Grid 12) := box27135_11_gram4_run0Rows.map Grid.ofRows
private theorem box27135_11_gram4_run0_eq : (box27135_11_gram3_left.bind (run row27135Orientation.signs 1 0x6094)) = box27135_11_gram4_run0 := by decide +kernel

private theorem box27135_11_gram4_run : box27135_11_gram3_left.bind (run row27135Orientation.signs 1 0x6094) = box27135_11_gram4_run0 :=
  box27135_11_gram4_run0_eq

private def box27135_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram4_run0 0 0 4 6 (-63506969555343) false).map Grid.toRows)
private def box27135_11_gram4_left : Option (Grid 12) := box27135_11_gram4_leftRows.map Grid.ofRows
private theorem box27135_11_gram4_left_eq : splitChild? row27135Orientation.signs box27135_11_gram4_run0 0 0 4 6 (-63506969555343) false = box27135_11_gram4_left := by decide +kernel

private def box27135_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram4_run0 0 0 4 6 (-63506969555343) true).map Grid.toRows)
private def box27135_11_gram4_right : Option (Grid 12) := box27135_11_gram4_rightRows.map Grid.ofRows
private theorem box27135_11_gram4_right_eq : splitChild? row27135Orientation.signs box27135_11_gram4_run0 0 0 4 6 (-63506969555343) true = box27135_11_gram4_right := by decide +kernel

private def box27135_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram4_left.bind (run row27135Orientation.signs 2 0x92a6a694))).map Grid.toRows)
private def box27135_11_gram5_run0 : Option (Grid 12) := box27135_11_gram5_run0Rows.map Grid.ofRows
private theorem box27135_11_gram5_run0_eq : (box27135_11_gram4_left.bind (run row27135Orientation.signs 2 0x92a6a694)) = box27135_11_gram5_run0 := by decide +kernel

private theorem box27135_11_gram5_run : box27135_11_gram4_left.bind (run row27135Orientation.signs 2 0x92a6a694) = box27135_11_gram5_run0 :=
  box27135_11_gram5_run0_eq

private def box27135_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram5_run0 0 0 4 6 (-82512469130465) false).map Grid.toRows)
private def box27135_11_gram5_left : Option (Grid 12) := box27135_11_gram5_leftRows.map Grid.ofRows
private theorem box27135_11_gram5_left_eq : splitChild? row27135Orientation.signs box27135_11_gram5_run0 0 0 4 6 (-82512469130465) false = box27135_11_gram5_left := by decide +kernel

private def box27135_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram5_run0 0 0 4 6 (-82512469130465) true).map Grid.toRows)
private def box27135_11_gram5_right : Option (Grid 12) := box27135_11_gram5_rightRows.map Grid.ofRows
private theorem box27135_11_gram5_right_eq : splitChild? row27135Orientation.signs box27135_11_gram5_run0 0 0 4 6 (-82512469130465) true = box27135_11_gram5_right := by decide +kernel

private def box27135_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram5_left.bind (run row27135Orientation.signs 15 0x312021a6329661a46394a194a264a1939341934091404296906292a6a694))).map Grid.toRows)
private def box27135_11_gram6_run0 : Option (Grid 12) := box27135_11_gram6_run0Rows.map Grid.ofRows
private theorem box27135_11_gram6_run0_eq : (box27135_11_gram5_left.bind (run row27135Orientation.signs 15 0x312021a6329661a46394a194a264a1939341934091404296906292a6a694)) = box27135_11_gram6_run0 := by decide +kernel

private theorem box27135_11_gram6_run : box27135_11_gram5_left.bind (run row27135Orientation.signs 15 0x312021a6329661a46394a194a264a1939341934091404296906292a6a694) = box27135_11_gram6_run0 :=
  box27135_11_gram6_run0_eq

def box27135_11_gram6 : Tree 12 := .close 15 0x312021a6329661a46394a194a264a1939341934091404296906292a6a694
private theorem box27135_11_gram6_checked : box27135_11_gram6.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram6_run (by decide +kernel)

private def box27135_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram5_right.bind (run row27135Orientation.signs 9 0x209660949062604292a642a64296a6946094))).map Grid.toRows)
private def box27135_11_gram7_run0 : Option (Grid 12) := box27135_11_gram7_run0Rows.map Grid.ofRows
private theorem box27135_11_gram7_run0_eq : (box27135_11_gram5_right.bind (run row27135Orientation.signs 9 0x209660949062604292a642a64296a6946094)) = box27135_11_gram7_run0 := by decide +kernel

private theorem box27135_11_gram7_run : box27135_11_gram5_right.bind (run row27135Orientation.signs 9 0x209660949062604292a642a64296a6946094) = box27135_11_gram7_run0 :=
  box27135_11_gram7_run0_eq

def box27135_11_gram7 : Tree 12 := .close 9 0x209660949062604292a642a64296a6946094
private theorem box27135_11_gram7_checked : box27135_11_gram7.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram7_run (by decide +kernel)

def box27135_11_gram5 : Tree 12 := .split 2 0x92a6a694 4 6 (-82512469130465) box27135_11_gram6 box27135_11_gram7
private theorem box27135_11_gram5_checked : box27135_11_gram5.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram5_run box27135_11_gram5_left_eq box27135_11_gram5_right_eq box27135_11_gram6_checked box27135_11_gram7_checked

private def box27135_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram4_right.bind (run row27135Orientation.signs 2 0x61946094))).map Grid.toRows)
private def box27135_11_gram8_run0 : Option (Grid 12) := box27135_11_gram8_run0Rows.map Grid.ofRows
private theorem box27135_11_gram8_run0_eq : (box27135_11_gram4_right.bind (run row27135Orientation.signs 2 0x61946094)) = box27135_11_gram8_run0 := by decide +kernel

private theorem box27135_11_gram8_run : box27135_11_gram4_right.bind (run row27135Orientation.signs 2 0x61946094) = box27135_11_gram8_run0 :=
  box27135_11_gram8_run0_eq

private def box27135_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram8_run0 0 0 0 9 (-138905226606711) false).map Grid.toRows)
private def box27135_11_gram8_left : Option (Grid 12) := box27135_11_gram8_leftRows.map Grid.ofRows
private theorem box27135_11_gram8_left_eq : splitChild? row27135Orientation.signs box27135_11_gram8_run0 0 0 0 9 (-138905226606711) false = box27135_11_gram8_left := by decide +kernel

private def box27135_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram8_run0 0 0 0 9 (-138905226606711) true).map Grid.toRows)
private def box27135_11_gram8_right : Option (Grid 12) := box27135_11_gram8_rightRows.map Grid.ofRows
private theorem box27135_11_gram8_right_eq : splitChild? row27135Orientation.signs box27135_11_gram8_run0 0 0 0 9 (-138905226606711) true = box27135_11_gram8_right := by decide +kernel

private def box27135_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram8_left.bind (run row27135Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27135_11_gram9_run0 : Option (Grid 12) := box27135_11_gram9_run0Rows.map Grid.ofRows
private theorem box27135_11_gram9_run0_eq : (box27135_11_gram8_left.bind (run row27135Orientation.signs 1 0x9140)) = box27135_11_gram9_run0 := by decide +kernel

private theorem box27135_11_gram9_run : box27135_11_gram8_left.bind (run row27135Orientation.signs 1 0x9140) = box27135_11_gram9_run0 :=
  box27135_11_gram9_run0_eq

def box27135_11_gram9 : Tree 12 := .close 1 0x9140
private theorem box27135_11_gram9_checked : box27135_11_gram9.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram9_run (by decide +kernel)

private def box27135_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340))).map Grid.toRows)
private def box27135_11_gram10_run0 : Option (Grid 12) := box27135_11_gram10_run0Rows.map Grid.ofRows
private theorem box27135_11_gram10_run0_eq : (box27135_11_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340)) = box27135_11_gram10_run0 := by decide +kernel

private theorem box27135_11_gram10_run : box27135_11_gram8_right.bind (run row27135Orientation.signs 2 0xa1939340) = box27135_11_gram10_run0 :=
  box27135_11_gram10_run0_eq

private def box27135_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram10_run0 0 0 4 6 (-44501469980221) false).map Grid.toRows)
private def box27135_11_gram10_left : Option (Grid 12) := box27135_11_gram10_leftRows.map Grid.ofRows
private theorem box27135_11_gram10_left_eq : splitChild? row27135Orientation.signs box27135_11_gram10_run0 0 0 4 6 (-44501469980221) false = box27135_11_gram10_left := by decide +kernel

private def box27135_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram10_run0 0 0 4 6 (-44501469980221) true).map Grid.toRows)
private def box27135_11_gram10_right : Option (Grid 12) := box27135_11_gram10_rightRows.map Grid.ofRows
private theorem box27135_11_gram10_right_eq : splitChild? row27135Orientation.signs box27135_11_gram10_run0 0 0 4 6 (-44501469980221) true = box27135_11_gram10_right := by decide +kernel

private def box27135_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram10_left.bind (run row27135Orientation.signs 27 0x526165a354a35391216091a461a495a3a193539191a495a3a19353919340a140a094a364a06450a390626340631092a661a4a6946394))).map Grid.toRows)
private def box27135_11_gram11_run0 : Option (Grid 12) := box27135_11_gram11_run0Rows.map Grid.ofRows
private theorem box27135_11_gram11_run0_eq : (box27135_11_gram10_left.bind (run row27135Orientation.signs 27 0x526165a354a35391216091a461a495a3a193539191a495a3a19353919340a140a094a364a06450a390626340631092a661a4a6946394)) = box27135_11_gram11_run0 := by decide +kernel

private theorem box27135_11_gram11_run : box27135_11_gram10_left.bind (run row27135Orientation.signs 27 0x526165a354a35391216091a461a495a3a193539191a495a3a19353919340a140a094a364a06450a390626340631092a661a4a6946394) = box27135_11_gram11_run0 :=
  box27135_11_gram11_run0_eq

private def box27135_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram11_run0 0 0 0 9 (-125611166925975) false).map Grid.toRows)
private def box27135_11_gram11_left : Option (Grid 12) := box27135_11_gram11_leftRows.map Grid.ofRows
private theorem box27135_11_gram11_left_eq : splitChild? row27135Orientation.signs box27135_11_gram11_run0 0 0 0 9 (-125611166925975) false = box27135_11_gram11_left := by decide +kernel

private def box27135_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram11_run0 0 0 0 9 (-125611166925975) true).map Grid.toRows)
private def box27135_11_gram11_right : Option (Grid 12) := box27135_11_gram11_rightRows.map Grid.ofRows
private theorem box27135_11_gram11_right_eq : splitChild? row27135Orientation.signs box27135_11_gram11_run0 0 0 0 9 (-125611166925975) true = box27135_11_gram11_right := by decide +kernel

private def box27135_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram11_left.bind (run row27135Orientation.signs 2 0x20966094))).map Grid.toRows)
private def box27135_11_gram12_run0 : Option (Grid 12) := box27135_11_gram12_run0Rows.map Grid.ofRows
private theorem box27135_11_gram12_run0_eq : (box27135_11_gram11_left.bind (run row27135Orientation.signs 2 0x20966094)) = box27135_11_gram12_run0 := by decide +kernel

private theorem box27135_11_gram12_run : box27135_11_gram11_left.bind (run row27135Orientation.signs 2 0x20966094) = box27135_11_gram12_run0 :=
  box27135_11_gram12_run0_eq

def box27135_11_gram12 : Tree 12 := .close 2 0x20966094
private theorem box27135_11_gram12_checked : box27135_11_gram12.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram12_run (by decide +kernel)

private def box27135_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram11_right.bind (run row27135Orientation.signs 32 0x403232414231429021909250325021304296329652a3925353915091a2603250914091a450a3a2633250a14052b66394a09495a365a353915091504154319340))).map Grid.toRows)
private def box27135_11_gram13_run0 : Option (Grid 12) := box27135_11_gram13_run0Rows.map Grid.ofRows
private theorem box27135_11_gram13_run0_eq : (box27135_11_gram11_right.bind (run row27135Orientation.signs 32 0x403232414231429021909250325021304296329652a3925353915091a2603250914091a450a3a2633250a14052b66394a09495a365a353915091504154319340)) = box27135_11_gram13_run0 := by decide +kernel

private theorem box27135_11_gram13_run : box27135_11_gram11_right.bind (run row27135Orientation.signs 32 0x403232414231429021909250325021304296329652a3925353915091a2603250914091a450a3a2633250a14052b66394a09495a365a353915091504154319340) = box27135_11_gram13_run0 :=
  box27135_11_gram13_run0_eq

def box27135_11_gram13 : Tree 12 := .close 32 0x403232414231429021909250325021304296329652a3925353915091a2603250914091a450a3a2633250a14052b66394a09495a365a353915091504154319340
private theorem box27135_11_gram13_checked : box27135_11_gram13.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram13_run (by decide +kernel)

def box27135_11_gram11 : Tree 12 := .split 27 0x526165a354a35391216091a461a495a3a193539191a495a3a19353919340a140a094a364a06450a390626340631092a661a4a6946394 0 9 (-125611166925975) box27135_11_gram12 box27135_11_gram13
private theorem box27135_11_gram11_checked : box27135_11_gram11.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram11_run box27135_11_gram11_left_eq box27135_11_gram11_right_eq box27135_11_gram12_checked box27135_11_gram13_checked

private def box27135_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram10_right.bind (run row27135Orientation.signs 11 0x9062923193403210906292312160614061a4a6946094))).map Grid.toRows)
private def box27135_11_gram14_run0 : Option (Grid 12) := box27135_11_gram14_run0Rows.map Grid.ofRows
private theorem box27135_11_gram14_run0_eq : (box27135_11_gram10_right.bind (run row27135Orientation.signs 11 0x9062923193403210906292312160614061a4a6946094)) = box27135_11_gram14_run0 := by decide +kernel

private theorem box27135_11_gram14_run : box27135_11_gram10_right.bind (run row27135Orientation.signs 11 0x9062923193403210906292312160614061a4a6946094) = box27135_11_gram14_run0 :=
  box27135_11_gram14_run0_eq

def box27135_11_gram14 : Tree 12 := .close 11 0x9062923193403210906292312160614061a4a6946094
private theorem box27135_11_gram14_checked : box27135_11_gram14.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram14_run (by decide +kernel)

def box27135_11_gram10 : Tree 12 := .split 2 0xa1939340 4 6 (-44501469980221) box27135_11_gram11 box27135_11_gram14
private theorem box27135_11_gram10_checked : box27135_11_gram10.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram10_run box27135_11_gram10_left_eq box27135_11_gram10_right_eq box27135_11_gram11_checked box27135_11_gram14_checked

def box27135_11_gram8 : Tree 12 := .split 2 0x61946094 0 9 (-138905226606711) box27135_11_gram9 box27135_11_gram10
private theorem box27135_11_gram8_checked : box27135_11_gram8.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram8_run box27135_11_gram8_left_eq box27135_11_gram8_right_eq box27135_11_gram9_checked box27135_11_gram10_checked

def box27135_11_gram4 : Tree 12 := .split 1 0x6094 4 6 (-63506969555343) box27135_11_gram5 box27135_11_gram8
private theorem box27135_11_gram4_checked : box27135_11_gram4.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram4_run box27135_11_gram4_left_eq box27135_11_gram4_right_eq box27135_11_gram5_checked box27135_11_gram8_checked

private def box27135_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140))).map Grid.toRows)
private def box27135_11_gram15_run0 : Option (Grid 12) := box27135_11_gram15_run0Rows.map Grid.ofRows
private theorem box27135_11_gram15_run0_eq : (box27135_11_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140)) = box27135_11_gram15_run0 := by decide +kernel

private theorem box27135_11_gram15_run : box27135_11_gram3_right.bind (run row27135Orientation.signs 3 0x504354919140) = box27135_11_gram15_run0 :=
  box27135_11_gram15_run0_eq

private def box27135_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram15_run0 0 0 4 6 (-63506969555343) false).map Grid.toRows)
private def box27135_11_gram15_left : Option (Grid 12) := box27135_11_gram15_leftRows.map Grid.ofRows
private theorem box27135_11_gram15_left_eq : splitChild? row27135Orientation.signs box27135_11_gram15_run0 0 0 4 6 (-63506969555343) false = box27135_11_gram15_left := by decide +kernel

private def box27135_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram15_run0 0 0 4 6 (-63506969555343) true).map Grid.toRows)
private def box27135_11_gram15_right : Option (Grid 12) := box27135_11_gram15_rightRows.map Grid.ofRows
private theorem box27135_11_gram15_right_eq : splitChild? row27135Orientation.signs box27135_11_gram15_run0 0 0 4 6 (-63506969555343) true = box27135_11_gram15_right := by decide +kernel

private def box27135_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram15_left.bind (run row27135Orientation.signs 3 0x92a676a4a694))).map Grid.toRows)
private def box27135_11_gram16_run0 : Option (Grid 12) := box27135_11_gram16_run0Rows.map Grid.ofRows
private theorem box27135_11_gram16_run0_eq : (box27135_11_gram15_left.bind (run row27135Orientation.signs 3 0x92a676a4a694)) = box27135_11_gram16_run0 := by decide +kernel

private theorem box27135_11_gram16_run : box27135_11_gram15_left.bind (run row27135Orientation.signs 3 0x92a676a4a694) = box27135_11_gram16_run0 :=
  box27135_11_gram16_run0_eq

private def box27135_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram16_run0 0 0 0 9 (-89667924283617) false).map Grid.toRows)
private def box27135_11_gram16_left : Option (Grid 12) := box27135_11_gram16_leftRows.map Grid.ofRows
private theorem box27135_11_gram16_left_eq : splitChild? row27135Orientation.signs box27135_11_gram16_run0 0 0 0 9 (-89667924283617) false = box27135_11_gram16_left := by decide +kernel

private def box27135_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram16_run0 0 0 0 9 (-89667924283617) true).map Grid.toRows)
private def box27135_11_gram16_right : Option (Grid 12) := box27135_11_gram16_rightRows.map Grid.ofRows
private theorem box27135_11_gram16_right_eq : splitChild? row27135Orientation.signs box27135_11_gram16_run0 0 0 0 9 (-89667924283617) true = box27135_11_gram16_right := by decide +kernel

private def box27135_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140))).map Grid.toRows)
private def box27135_11_gram17_run0 : Option (Grid 12) := box27135_11_gram17_run0Rows.map Grid.ofRows
private theorem box27135_11_gram17_run0_eq : (box27135_11_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140)) = box27135_11_gram17_run0 := by decide +kernel

private theorem box27135_11_gram17_run : box27135_11_gram16_left.bind (run row27135Orientation.signs 5 0x639493409310a0949140) = box27135_11_gram17_run0 :=
  box27135_11_gram17_run0_eq

private def box27135_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram17_run0 0 0 4 6 (-82512469130465) false).map Grid.toRows)
private def box27135_11_gram17_left : Option (Grid 12) := box27135_11_gram17_leftRows.map Grid.ofRows
private theorem box27135_11_gram17_left_eq : splitChild? row27135Orientation.signs box27135_11_gram17_run0 0 0 4 6 (-82512469130465) false = box27135_11_gram17_left := by decide +kernel

private def box27135_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram17_run0 0 0 4 6 (-82512469130465) true).map Grid.toRows)
private def box27135_11_gram17_right : Option (Grid 12) := box27135_11_gram17_rightRows.map Grid.ofRows
private theorem box27135_11_gram17_right_eq : splitChild? row27135Orientation.signs box27135_11_gram17_run0 0 0 4 6 (-82512469130465) true = box27135_11_gram17_right := by decide +kernel

private def box27135_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram17_left.bind (run row27135Orientation.signs 11 0xa7647640742070a997a642a6429676a4a69460946043))).map Grid.toRows)
private def box27135_11_gram18_run0 : Option (Grid 12) := box27135_11_gram18_run0Rows.map Grid.ofRows
private theorem box27135_11_gram18_run0_eq : (box27135_11_gram17_left.bind (run row27135Orientation.signs 11 0xa7647640742070a997a642a6429676a4a69460946043)) = box27135_11_gram18_run0 := by decide +kernel

private theorem box27135_11_gram18_run : box27135_11_gram17_left.bind (run row27135Orientation.signs 11 0xa7647640742070a997a642a6429676a4a69460946043) = box27135_11_gram18_run0 :=
  box27135_11_gram18_run0_eq

def box27135_11_gram18 : Tree 12 := .close 11 0xa7647640742070a997a642a6429676a4a69460946043
private theorem box27135_11_gram18_checked : box27135_11_gram18.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram18_run (by decide +kernel)

private def box27135_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram17_right.bind (run row27135Orientation.signs 12 0x60a770a6a09460946074906292a676a4a694609470646043))).map Grid.toRows)
private def box27135_11_gram19_run0 : Option (Grid 12) := box27135_11_gram19_run0Rows.map Grid.ofRows
private theorem box27135_11_gram19_run0_eq : (box27135_11_gram17_right.bind (run row27135Orientation.signs 12 0x60a770a6a09460946074906292a676a4a694609470646043)) = box27135_11_gram19_run0 := by decide +kernel

private theorem box27135_11_gram19_run : box27135_11_gram17_right.bind (run row27135Orientation.signs 12 0x60a770a6a09460946074906292a676a4a694609470646043) = box27135_11_gram19_run0 :=
  box27135_11_gram19_run0_eq

def box27135_11_gram19 : Tree 12 := .close 12 0x60a770a6a09460946074906292a676a4a694609470646043
private theorem box27135_11_gram19_checked : box27135_11_gram19.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram19_run (by decide +kernel)

def box27135_11_gram17 : Tree 12 := .split 5 0x639493409310a0949140 4 6 (-82512469130465) box27135_11_gram18 box27135_11_gram19
private theorem box27135_11_gram17_checked : box27135_11_gram17.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram17_run box27135_11_gram17_left_eq box27135_11_gram17_right_eq box27135_11_gram18_checked box27135_11_gram19_checked

private def box27135_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram16_right.bind (run row27135Orientation.signs 21 0x764242312160325076406140521052b642a6429665a46094706461436043504154a06394a09493409310))).map Grid.toRows)
private def box27135_11_gram20_run0 : Option (Grid 12) := box27135_11_gram20_run0Rows.map Grid.ofRows
private theorem box27135_11_gram20_run0_eq : (box27135_11_gram16_right.bind (run row27135Orientation.signs 21 0x764242312160325076406140521052b642a6429665a46094706461436043504154a06394a09493409310)) = box27135_11_gram20_run0 := by decide +kernel

private theorem box27135_11_gram20_run : box27135_11_gram16_right.bind (run row27135Orientation.signs 21 0x764242312160325076406140521052b642a6429665a46094706461436043504154a06394a09493409310) = box27135_11_gram20_run0 :=
  box27135_11_gram20_run0_eq

def box27135_11_gram20 : Tree 12 := .close 21 0x764242312160325076406140521052b642a6429665a46094706461436043504154a06394a09493409310
private theorem box27135_11_gram20_checked : box27135_11_gram20.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram20_run (by decide +kernel)

def box27135_11_gram16 : Tree 12 := .split 3 0x92a676a4a694 0 9 (-89667924283617) box27135_11_gram17 box27135_11_gram20
private theorem box27135_11_gram16_checked : box27135_11_gram16.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram16_run box27135_11_gram16_left_eq box27135_11_gram16_right_eq box27135_11_gram17_checked box27135_11_gram20_checked

private def box27135_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram15_right.bind (run row27135Orientation.signs 1 0x6094))).map Grid.toRows)
private def box27135_11_gram21_run0 : Option (Grid 12) := box27135_11_gram21_run0Rows.map Grid.ofRows
private theorem box27135_11_gram21_run0_eq : (box27135_11_gram15_right.bind (run row27135Orientation.signs 1 0x6094)) = box27135_11_gram21_run0 := by decide +kernel

private theorem box27135_11_gram21_run : box27135_11_gram15_right.bind (run row27135Orientation.signs 1 0x6094) = box27135_11_gram21_run0 :=
  box27135_11_gram21_run0_eq

private def box27135_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram21_run0 0 0 0 9 (-89667924283617) false).map Grid.toRows)
private def box27135_11_gram21_left : Option (Grid 12) := box27135_11_gram21_leftRows.map Grid.ofRows
private theorem box27135_11_gram21_left_eq : splitChild? row27135Orientation.signs box27135_11_gram21_run0 0 0 0 9 (-89667924283617) false = box27135_11_gram21_left := by decide +kernel

private def box27135_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram21_run0 0 0 0 9 (-89667924283617) true).map Grid.toRows)
private def box27135_11_gram21_right : Option (Grid 12) := box27135_11_gram21_rightRows.map Grid.ofRows
private theorem box27135_11_gram21_right_eq : splitChild? row27135Orientation.signs box27135_11_gram21_run0 0 0 0 9 (-89667924283617) true = box27135_11_gram21_right := by decide +kernel

private def box27135_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram21_left.bind (run row27135Orientation.signs 9 0xa39454a0934093105210a094609450919140))).map Grid.toRows)
private def box27135_11_gram22_run0 : Option (Grid 12) := box27135_11_gram22_run0Rows.map Grid.ofRows
private theorem box27135_11_gram22_run0_eq : (box27135_11_gram21_left.bind (run row27135Orientation.signs 9 0xa39454a0934093105210a094609450919140)) = box27135_11_gram22_run0 := by decide +kernel

private theorem box27135_11_gram22_run : box27135_11_gram21_left.bind (run row27135Orientation.signs 9 0xa39454a0934093105210a094609450919140) = box27135_11_gram22_run0 :=
  box27135_11_gram22_run0_eq

private def box27135_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram22_run0 0 0 4 6 (-44501469980221) false).map Grid.toRows)
private def box27135_11_gram22_left : Option (Grid 12) := box27135_11_gram22_leftRows.map Grid.ofRows
private theorem box27135_11_gram22_left_eq : splitChild? row27135Orientation.signs box27135_11_gram22_run0 0 0 4 6 (-44501469980221) false = box27135_11_gram22_left := by decide +kernel

private def box27135_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram22_run0 0 0 4 6 (-44501469980221) true).map Grid.toRows)
private def box27135_11_gram22_right : Option (Grid 12) := box27135_11_gram22_rightRows.map Grid.ofRows
private theorem box27135_11_gram22_right_eq : splitChild? row27135Orientation.signs box27135_11_gram22_run0 0 0 4 6 (-44501469980221) true = box27135_11_gram22_right := by decide +kernel

private def box27135_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram22_left.bind (run row27135Orientation.signs 18 0x60424231214042302130429692503250521052b665a32130325052b692a665a4a6946394))).map Grid.toRows)
private def box27135_11_gram23_run0 : Option (Grid 12) := box27135_11_gram23_run0Rows.map Grid.ofRows
private theorem box27135_11_gram23_run0_eq : (box27135_11_gram22_left.bind (run row27135Orientation.signs 18 0x60424231214042302130429692503250521052b665a32130325052b692a665a4a6946394)) = box27135_11_gram23_run0 := by decide +kernel

private theorem box27135_11_gram23_run : box27135_11_gram22_left.bind (run row27135Orientation.signs 18 0x60424231214042302130429692503250521052b665a32130325052b692a665a4a6946394) = box27135_11_gram23_run0 :=
  box27135_11_gram23_run0_eq

def box27135_11_gram23 : Tree 12 := .close 18 0x60424231214042302130429692503250521052b665a32130325052b692a665a4a6946394
private theorem box27135_11_gram23_checked : box27135_11_gram23.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram23_run (by decide +kernel)

private def box27135_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram22_right.bind (run row27135Orientation.signs 3 0x7062a6946094))).map Grid.toRows)
private def box27135_11_gram24_run0 : Option (Grid 12) := box27135_11_gram24_run0Rows.map Grid.ofRows
private theorem box27135_11_gram24_run0_eq : (box27135_11_gram22_right.bind (run row27135Orientation.signs 3 0x7062a6946094)) = box27135_11_gram24_run0 := by decide +kernel

private theorem box27135_11_gram24_run : box27135_11_gram22_right.bind (run row27135Orientation.signs 3 0x7062a6946094) = box27135_11_gram24_run0 :=
  box27135_11_gram24_run0_eq

private def box27135_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram24_run0 0 0 0 9 (-101977249864391) false).map Grid.toRows)
private def box27135_11_gram24_left : Option (Grid 12) := box27135_11_gram24_leftRows.map Grid.ofRows
private theorem box27135_11_gram24_left_eq : splitChild? row27135Orientation.signs box27135_11_gram24_run0 0 0 0 9 (-101977249864391) false = box27135_11_gram24_left := by decide +kernel

private def box27135_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram24_run0 0 0 0 9 (-101977249864391) true).map Grid.toRows)
private def box27135_11_gram24_right : Option (Grid 12) := box27135_11_gram24_rightRows.map Grid.ofRows
private theorem box27135_11_gram24_right_eq : splitChild? row27135Orientation.signs box27135_11_gram24_run0 0 0 0 9 (-101977249864391) true = box27135_11_gram24_right := by decide +kernel

private def box27135_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram24_left.bind (run row27135Orientation.signs 32 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6b296b06495a365a3a263925353915091b950b45032507540521052b695a365a3b0a3b463b06270625391509154316340a3946394a094609495a3539193409140))).map Grid.toRows)
private def box27135_11_gram25_run0 : Option (Grid 12) := box27135_11_gram25_run0Rows.map Grid.ofRows
private theorem box27135_11_gram25_run0_eq : (box27135_11_gram24_left.bind (run row27135Orientation.signs 32 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6b296b06495a365a3a263925353915091b950b45032507540521052b695a365a3b0a3b463b06270625391509154316340a3946394a094609495a3539193409140)) = box27135_11_gram25_run0 := by decide +kernel

private def box27135_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram25_run0.bind (run row27135Orientation.signs 20 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6))).map Grid.toRows)
private def box27135_11_gram25_run32 : Option (Grid 12) := box27135_11_gram25_run32Rows.map Grid.ofRows
private theorem box27135_11_gram25_run32_eq : (box27135_11_gram25_run0.bind (run row27135Orientation.signs 20 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6)) = box27135_11_gram25_run32 := by decide +kernel

private theorem box27135_11_gram25_run : box27135_11_gram24_left.bind (run row27135Orientation.signs 52 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6b296b06495a365a3a263925353915091b950b45032507540521052b695a365a3b0a3b463b06270625391509154316340a3946394a094609495a3539193409140) = box27135_11_gram25_run32 :=
  run_from_eq row27135Orientation.signs 32 20 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6b296b06495a365a3a263925353915091b950b45032507540521052b695a365a3b0a3b463b06270625391509154316340a3946394a094609495a3539193409140 box27135_11_gram25_run0_eq (box27135_11_gram25_run32_eq)

def box27135_11_gram25 : Tree 12 := .close 52 0xa032329132a0a2902190a2609260925032509140213052b6a09465a3906252b09250a62052a752b6b296b06495a365a3a263925353915091b950b45032507540521052b695a365a3b0a3b463b06270625391509154316340a3946394a094609495a3539193409140
private theorem box27135_11_gram25_checked : box27135_11_gram25.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram25_run (by decide +kernel)

private def box27135_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram24_right.bind (run row27135Orientation.signs 13 0x70646072706260a7706476407620706476207064762070a4a094))).map Grid.toRows)
private def box27135_11_gram26_run0 : Option (Grid 12) := box27135_11_gram26_run0Rows.map Grid.ofRows
private theorem box27135_11_gram26_run0_eq : (box27135_11_gram24_right.bind (run row27135Orientation.signs 13 0x70646072706260a7706476407620706476207064762070a4a094)) = box27135_11_gram26_run0 := by decide +kernel

private theorem box27135_11_gram26_run : box27135_11_gram24_right.bind (run row27135Orientation.signs 13 0x70646072706260a7706476407620706476207064762070a4a094) = box27135_11_gram26_run0 :=
  box27135_11_gram26_run0_eq

def box27135_11_gram26 : Tree 12 := .close 13 0x70646072706260a7706476407620706476207064762070a4a094
private theorem box27135_11_gram26_checked : box27135_11_gram26.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram26_run (by decide +kernel)

def box27135_11_gram24 : Tree 12 := .split 3 0x7062a6946094 0 9 (-101977249864391) box27135_11_gram25 box27135_11_gram26
private theorem box27135_11_gram24_checked : box27135_11_gram24.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram24_run box27135_11_gram24_left_eq box27135_11_gram24_right_eq box27135_11_gram25_checked box27135_11_gram26_checked

def box27135_11_gram22 : Tree 12 := .split 9 0xa39454a0934093105210a094609450919140 4 6 (-44501469980221) box27135_11_gram23 box27135_11_gram24
private theorem box27135_11_gram22_checked : box27135_11_gram22.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram22_run box27135_11_gram22_left_eq box27135_11_gram22_right_eq box27135_11_gram23_checked box27135_11_gram24_checked

private def box27135_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram21_right.bind (run row27135Orientation.signs 6 0x52105091a14054a0a0949140))).map Grid.toRows)
private def box27135_11_gram27_run0 : Option (Grid 12) := box27135_11_gram27_run0Rows.map Grid.ofRows
private theorem box27135_11_gram27_run0_eq : (box27135_11_gram21_right.bind (run row27135Orientation.signs 6 0x52105091a14054a0a0949140)) = box27135_11_gram27_run0 := by decide +kernel

private theorem box27135_11_gram27_run : box27135_11_gram21_right.bind (run row27135Orientation.signs 6 0x52105091a14054a0a0949140) = box27135_11_gram27_run0 :=
  box27135_11_gram27_run0_eq

private def box27135_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram27_run0 0 0 4 6 (-44501469980221) false).map Grid.toRows)
private def box27135_11_gram27_left : Option (Grid 12) := box27135_11_gram27_leftRows.map Grid.ofRows
private theorem box27135_11_gram27_left_eq : splitChild? row27135Orientation.signs box27135_11_gram27_run0 0 0 4 6 (-44501469980221) false = box27135_11_gram27_left := by decide +kernel

private def box27135_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram27_run0 0 0 4 6 (-44501469980221) true).map Grid.toRows)
private def box27135_11_gram27_right : Option (Grid 12) := box27135_11_gram27_rightRows.map Grid.ofRows
private theorem box27135_11_gram27_right_eq : splitChild? row27135Orientation.signs box27135_11_gram27_run0 0 0 4 6 (-44501469980221) true = box27135_11_gram27_right := by decide +kernel

private def box27135_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram27_left.bind (run row27135Orientation.signs 19 0x4032324121904260214042302130429660946074706476a2a2319250325052b665a460a4a694))).map Grid.toRows)
private def box27135_11_gram28_run0 : Option (Grid 12) := box27135_11_gram28_run0Rows.map Grid.ofRows
private theorem box27135_11_gram28_run0_eq : (box27135_11_gram27_left.bind (run row27135Orientation.signs 19 0x4032324121904260214042302130429660946074706476a2a2319250325052b665a460a4a694)) = box27135_11_gram28_run0 := by decide +kernel

private theorem box27135_11_gram28_run : box27135_11_gram27_left.bind (run row27135Orientation.signs 19 0x4032324121904260214042302130429660946074706476a2a2319250325052b665a460a4a694) = box27135_11_gram28_run0 :=
  box27135_11_gram28_run0_eq

def box27135_11_gram28 : Tree 12 := .close 19 0x4032324121904260214042302130429660946074706476a2a2319250325052b665a460a4a694
private theorem box27135_11_gram28_checked : box27135_11_gram28.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram28_run (by decide +kernel)

private def box27135_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram27_right.bind (run row27135Orientation.signs 1 0xa694))).map Grid.toRows)
private def box27135_11_gram29_run0 : Option (Grid 12) := box27135_11_gram29_run0Rows.map Grid.ofRows
private theorem box27135_11_gram29_run0_eq : (box27135_11_gram27_right.bind (run row27135Orientation.signs 1 0xa694)) = box27135_11_gram29_run0 := by decide +kernel

private theorem box27135_11_gram29_run : box27135_11_gram27_right.bind (run row27135Orientation.signs 1 0xa694) = box27135_11_gram29_run0 :=
  box27135_11_gram29_run0_eq

private def box27135_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram29_run0 0 0 0 9 (-77358598702844) false).map Grid.toRows)
private def box27135_11_gram29_left : Option (Grid 12) := box27135_11_gram29_leftRows.map Grid.ofRows
private theorem box27135_11_gram29_left_eq : splitChild? row27135Orientation.signs box27135_11_gram29_run0 0 0 0 9 (-77358598702844) false = box27135_11_gram29_left := by decide +kernel

private def box27135_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram29_run0 0 0 0 9 (-77358598702844) true).map Grid.toRows)
private def box27135_11_gram29_right : Option (Grid 12) := box27135_11_gram29_rightRows.map Grid.ofRows
private theorem box27135_11_gram29_right_eq : splitChild? row27135Orientation.signs box27135_11_gram29_run0 0 0 0 9 (-77358598702844) true = box27135_11_gram29_right := by decide +kernel

private def box27135_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram29_left.bind (run row27135Orientation.signs 19 0xa072a2312190213092533250521052b665a350915341a14070a4a3946394a094934091409310))).map Grid.toRows)
private def box27135_11_gram30_run0 : Option (Grid 12) := box27135_11_gram30_run0Rows.map Grid.ofRows
private theorem box27135_11_gram30_run0_eq : (box27135_11_gram29_left.bind (run row27135Orientation.signs 19 0xa072a2312190213092533250521052b665a350915341a14070a4a3946394a094934091409310)) = box27135_11_gram30_run0 := by decide +kernel

private theorem box27135_11_gram30_run : box27135_11_gram29_left.bind (run row27135Orientation.signs 19 0xa072a2312190213092533250521052b665a350915341a14070a4a3946394a094934091409310) = box27135_11_gram30_run0 :=
  box27135_11_gram30_run0_eq

def box27135_11_gram30 : Tree 12 := .close 19 0xa072a2312190213092533250521052b665a350915341a14070a4a3946394a094934091409310
private theorem box27135_11_gram30_checked : box27135_11_gram30.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram30_run (by decide +kernel)

private def box27135_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram29_right.bind (run row27135Orientation.signs 16 0x90a4a072a2313250521052b6a19565a4509195a054a0a14070a4a09450919140))).map Grid.toRows)
private def box27135_11_gram31_run0 : Option (Grid 12) := box27135_11_gram31_run0Rows.map Grid.ofRows
private theorem box27135_11_gram31_run0_eq : (box27135_11_gram29_right.bind (run row27135Orientation.signs 16 0x90a4a072a2313250521052b6a19565a4509195a054a0a14070a4a09450919140)) = box27135_11_gram31_run0 := by decide +kernel

private theorem box27135_11_gram31_run : box27135_11_gram29_right.bind (run row27135Orientation.signs 16 0x90a4a072a2313250521052b6a19565a4509195a054a0a14070a4a09450919140) = box27135_11_gram31_run0 :=
  box27135_11_gram31_run0_eq

def box27135_11_gram31 : Tree 12 := .close 16 0x90a4a072a2313250521052b6a19565a4509195a054a0a14070a4a09450919140
private theorem box27135_11_gram31_checked : box27135_11_gram31.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram31_run (by decide +kernel)

def box27135_11_gram29 : Tree 12 := .split 1 0xa694 0 9 (-77358598702844) box27135_11_gram30 box27135_11_gram31
private theorem box27135_11_gram29_checked : box27135_11_gram29.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram29_run box27135_11_gram29_left_eq box27135_11_gram29_right_eq box27135_11_gram30_checked box27135_11_gram31_checked

def box27135_11_gram27 : Tree 12 := .split 6 0x52105091a14054a0a0949140 4 6 (-44501469980221) box27135_11_gram28 box27135_11_gram29
private theorem box27135_11_gram27_checked : box27135_11_gram27.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram27_run box27135_11_gram27_left_eq box27135_11_gram27_right_eq box27135_11_gram28_checked box27135_11_gram29_checked

def box27135_11_gram21 : Tree 12 := .split 1 0x6094 0 9 (-89667924283617) box27135_11_gram22 box27135_11_gram27
private theorem box27135_11_gram21_checked : box27135_11_gram21.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram21_run box27135_11_gram21_left_eq box27135_11_gram21_right_eq box27135_11_gram22_checked box27135_11_gram27_checked

def box27135_11_gram15 : Tree 12 := .split 3 0x504354919140 4 6 (-63506969555343) box27135_11_gram16 box27135_11_gram21
private theorem box27135_11_gram15_checked : box27135_11_gram15.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram15_run box27135_11_gram15_left_eq box27135_11_gram15_right_eq box27135_11_gram16_checked box27135_11_gram21_checked

def box27135_11_gram3 : Tree 12 := .split 0 0x0 0 9 (-114286575445164) box27135_11_gram4 box27135_11_gram15
private theorem box27135_11_gram3_checked : box27135_11_gram3.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram3_run box27135_11_gram3_left_eq box27135_11_gram3_right_eq box27135_11_gram4_checked box27135_11_gram15_checked

def box27135_11_gram1 : Tree 12 := .split 0 0x0 4 6 (-101517968705587) box27135_11_gram2 box27135_11_gram3
private theorem box27135_11_gram1_checked : box27135_11_gram1.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27135_11_gram1_run box27135_11_gram1_left_eq box27135_11_gram1_right_eq box27135_11_gram2_checked box27135_11_gram3_checked

private def box27135_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a09495a090a5a094a05353415041549090a5a09450415490935090a5a0945091))).map Grid.toRows)
private def box27135_11_gram32_run0 : Option (Grid 12) := box27135_11_gram32_run0Rows.map Grid.ofRows
private theorem box27135_11_gram32_run0_eq : (box27135_11_gram0_right.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a09495a090a5a094a05353415041549090a5a09450415490935090a5a0945091)) = box27135_11_gram32_run0 := by decide +kernel

private def box27135_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram32_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341))).map Grid.toRows)
private def box27135_11_gram32_run32 : Option (Grid 12) := box27135_11_gram32_run32Rows.map Grid.ofRows
private theorem box27135_11_gram32_run32_eq : (box27135_11_gram32_run0.bind (run row27135Orientation.signs 32 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341)) = box27135_11_gram32_run32 := by decide +kernel

private def box27135_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram32_run32.bind (run row27135Orientation.signs 11 0x90a5a094a0535341504195a0549090a5a394a094a053))).map Grid.toRows)
private def box27135_11_gram32_run64 : Option (Grid 12) := box27135_11_gram32_run64Rows.map Grid.ofRows
private theorem box27135_11_gram32_run64_eq : (box27135_11_gram32_run32.bind (run row27135Orientation.signs 11 0x90a5a094a0535341504195a0549090a5a394a094a053)) = box27135_11_gram32_run64 := by decide +kernel

private theorem box27135_11_gram32_run : box27135_11_gram0_right.bind (run row27135Orientation.signs 75 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a09495a090a5a094a05353415041549090a5a09450415490935090a5a0945091) = box27135_11_gram32_run64 :=
  run_from_eq row27135Orientation.signs 32 43 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a09495a090a5a094a05353415041549090a5a09450415490935090a5a0945091 box27135_11_gram32_run0_eq (run_from_eq row27135Orientation.signs 32 11 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341 box27135_11_gram32_run32_eq (box27135_11_gram32_run64_eq))

private def box27135_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram32_run64 0 0 4 6 (-101517968705587) false).map Grid.toRows)
private def box27135_11_gram32_left : Option (Grid 12) := box27135_11_gram32_leftRows.map Grid.ofRows
private theorem box27135_11_gram32_left_eq : splitChild? row27135Orientation.signs box27135_11_gram32_run64 0 0 4 6 (-101517968705587) false = box27135_11_gram32_left := by decide +kernel

private def box27135_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27135Orientation.signs box27135_11_gram32_run64 0 0 4 6 (-101517968705587) true).map Grid.toRows)
private def box27135_11_gram32_right : Option (Grid 12) := box27135_11_gram32_rightRows.map Grid.ofRows
private theorem box27135_11_gram32_right_eq : splitChild? row27135Orientation.signs box27135_11_gram32_run64 0 0 4 6 (-101517968705587) true = box27135_11_gram32_right := by decide +kernel

private def box27135_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram32_left.bind (run row27135Orientation.signs 3 0x60a4a6946094))).map Grid.toRows)
private def box27135_11_gram33_run0 : Option (Grid 12) := box27135_11_gram33_run0Rows.map Grid.ofRows
private theorem box27135_11_gram33_run0_eq : (box27135_11_gram32_left.bind (run row27135Orientation.signs 3 0x60a4a6946094)) = box27135_11_gram33_run0 := by decide +kernel

private theorem box27135_11_gram33_run : box27135_11_gram32_left.bind (run row27135Orientation.signs 3 0x60a4a6946094) = box27135_11_gram33_run0 :=
  box27135_11_gram33_run0_eq

def box27135_11_gram33 : Tree 12 := .close 3 0x60a4a6946094
private theorem box27135_11_gram33_checked : box27135_11_gram33.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box27135_11_gram33_run (by decide +kernel)

private def box27135_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram32_right.bind (run row27135Orientation.signs 32 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340))).map Grid.toRows)
private def box27135_11_gram34_run0 : Option (Grid 12) := box27135_11_gram34_run0Rows.map Grid.ofRows
private theorem box27135_11_gram34_run0_eq : (box27135_11_gram32_right.bind (run row27135Orientation.signs 32 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340)) = box27135_11_gram34_run0 := by decide +kernel

private def box27135_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram34_run0.bind (run row27135Orientation.signs 32 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490))).map Grid.toRows)
private def box27135_11_gram34_run32 : Option (Grid 12) := box27135_11_gram34_run32Rows.map Grid.ofRows
private theorem box27135_11_gram34_run32_eq : (box27135_11_gram34_run0.bind (run row27135Orientation.signs 32 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490)) = box27135_11_gram34_run32 := by decide +kernel

private def box27135_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27135_11_gram34_run32.bind (run row27135Orientation.signs 10 0x95a0954050a990a5a095a09495a0954050a990a5))).map Grid.toRows)
private def box27135_11_gram34_run64 : Option (Grid 12) := box27135_11_gram34_run64Rows.map Grid.ofRows
private theorem box27135_11_gram34_run64_eq : (box27135_11_gram34_run32.bind (run row27135Orientation.signs 10 0x95a0954050a990a5a095a09495a0954050a990a5)) = box27135_11_gram34_run64 := by decide +kernel

private theorem box27135_11_gram34_run : box27135_11_gram32_right.bind (run row27135Orientation.signs 74 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340) = box27135_11_gram34_run64 :=
  run_from_eq row27135Orientation.signs 32 42 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340 box27135_11_gram34_run0_eq (run_from_eq row27135Orientation.signs 32 10 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a05490 box27135_11_gram34_run32_eq (box27135_11_gram34_run64_eq))

def box27135_11_gram34 : Tree 12 := .close 74 0x95a0954050a990a5a095a09495a0954050a990a5a095a09495a0954050a990a5a094a0535341504195a05490954050a990a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a054909540934090a5a394a094a0535341504195a0549095409340
private theorem box27135_11_gram34_checked : box27135_11_gram34.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box27135_11_gram34_run (by decide +kernel)

def box27135_11_gram32 : Tree 12 := .split 75 0x90a5a094a0535341504195a0549090a5a394a094a0535341504195a05490934090a5a394a094a0535341504195a05490934090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094a0535341504195a0549090a5a094504195a0549090a5a09495a090a5a094a05353415041549090a5a09450415490935090a5a0945091 4 6 (-101517968705587) box27135_11_gram33 box27135_11_gram34
private theorem box27135_11_gram32_checked : box27135_11_gram32.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27135_11_gram32_run box27135_11_gram32_left_eq box27135_11_gram32_right_eq box27135_11_gram33_checked box27135_11_gram34_checked

def box27135_11_gram0 : Tree 12 := .split 10 0x21303210213032102130321064a9a04390412130 0 9 (-65049273122070) box27135_11_gram1 box27135_11_gram32
private theorem box27135_11_gram0_checked : box27135_11_gram0.checkToFrom row27135Orientation.signs (fun _ => false) box27135_11_start = true :=
  Tree.checkToFrom_split_eq box27135_11_gram0_run box27135_11_gram0_left_eq box27135_11_gram0_right_eq box27135_11_gram1_checked box27135_11_gram32_checked

def box27135_11 : CoherenceTree 12 := .box box27135_11_gram0

theorem box27135_11_checked : box27135_11.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27135Pattern) (s := row27135Orientation.signs) (cuts := row27135Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27135_11_gram0)
    box27135_11_start_eq box27135_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
