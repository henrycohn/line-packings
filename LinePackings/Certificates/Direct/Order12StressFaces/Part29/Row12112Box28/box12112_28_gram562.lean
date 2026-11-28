module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram562_run : box12112_28_gram561_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram561_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram561_left

private def box12112_28_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram561_left 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram562_left : Option (Grid 12) := box12112_28_gram562_leftRows.map Grid.ofRows
private theorem box12112_28_gram562_left_eq : splitChild? row12112Orientation.signs box12112_28_gram561_left 0 0 2 3 (76210373282339) false = box12112_28_gram562_left := by decide +kernel

private def box12112_28_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram561_left 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram562_right : Option (Grid 12) := box12112_28_gram562_rightRows.map Grid.ofRows
private theorem box12112_28_gram562_right_eq : splitChild? row12112Orientation.signs box12112_28_gram561_left 0 0 2 3 (76210373282339) true = box12112_28_gram562_right := by decide +kernel

private def box12112_28_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram562_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_28_gram563_run0 : Option (Grid 12) := box12112_28_gram563_run0Rows.map Grid.ofRows
private theorem box12112_28_gram563_run0_eq : (box12112_28_gram562_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram563_run0 := by decide +kernel

private theorem box12112_28_gram563_run : box12112_28_gram562_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram563_run0 :=
  box12112_28_gram563_run0_eq

private def box12112_28_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram563_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram563_left : Option (Grid 12) := box12112_28_gram563_leftRows.map Grid.ofRows
private theorem box12112_28_gram563_left_eq : splitChild? row12112Orientation.signs box12112_28_gram563_run0 0 0 3 6 (9193845359897) false = box12112_28_gram563_left := by decide +kernel

private def box12112_28_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram563_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram563_right : Option (Grid 12) := box12112_28_gram563_rightRows.map Grid.ofRows
private theorem box12112_28_gram563_right_eq : splitChild? row12112Orientation.signs box12112_28_gram563_run0 0 0 3 6 (9193845359897) true = box12112_28_gram563_right := by decide +kernel

private def box12112_28_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram563_left.bind (run row12112Orientation.signs 4 0x7263b16265326132))).map Grid.toRows)
private def box12112_28_gram564_run0 : Option (Grid 12) := box12112_28_gram564_run0Rows.map Grid.ofRows
private theorem box12112_28_gram564_run0_eq : (box12112_28_gram563_left.bind (run row12112Orientation.signs 4 0x7263b16265326132)) = box12112_28_gram564_run0 := by decide +kernel

private theorem box12112_28_gram564_run : box12112_28_gram563_left.bind (run row12112Orientation.signs 4 0x7263b16265326132) = box12112_28_gram564_run0 :=
  box12112_28_gram564_run0_eq

private def box12112_28_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram564_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram564_left : Option (Grid 12) := box12112_28_gram564_leftRows.map Grid.ofRows
private theorem box12112_28_gram564_left_eq : splitChild? row12112Orientation.signs box12112_28_gram564_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram564_left := by decide +kernel

private def box12112_28_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram564_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram564_right : Option (Grid 12) := box12112_28_gram564_rightRows.map Grid.ofRows
private theorem box12112_28_gram564_right_eq : splitChild? row12112Orientation.signs box12112_28_gram564_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram564_right := by decide +kernel

private def box12112_28_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram564_left.bind (run row12112Orientation.signs 5 0x76838652653272835382))).map Grid.toRows)
private def box12112_28_gram565_run0 : Option (Grid 12) := box12112_28_gram565_run0Rows.map Grid.ofRows
private theorem box12112_28_gram565_run0_eq : (box12112_28_gram564_left.bind (run row12112Orientation.signs 5 0x76838652653272835382)) = box12112_28_gram565_run0 := by decide +kernel

private theorem box12112_28_gram565_run : box12112_28_gram564_left.bind (run row12112Orientation.signs 5 0x76838652653272835382) = box12112_28_gram565_run0 :=
  box12112_28_gram565_run0_eq

private def box12112_28_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram565_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram565_left : Option (Grid 12) := box12112_28_gram565_leftRows.map Grid.ofRows
private theorem box12112_28_gram565_left_eq : splitChild? row12112Orientation.signs box12112_28_gram565_run0 0 0 2 3 (68305038111734) false = box12112_28_gram565_left := by decide +kernel

private def box12112_28_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram565_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram565_right : Option (Grid 12) := box12112_28_gram565_rightRows.map Grid.ofRows
private theorem box12112_28_gram565_right_eq : splitChild? row12112Orientation.signs box12112_28_gram565_run0 0 0 2 3 (68305038111734) true = box12112_28_gram565_right := by decide +kernel

private def box12112_28_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram565_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b3729362b263b3726532713251329271b276768372835382863281322130))).map Grid.toRows)
private def box12112_28_gram566_run0 : Option (Grid 12) := box12112_28_gram566_run0Rows.map Grid.ofRows
private theorem box12112_28_gram566_run0_eq : (box12112_28_gram565_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b3729362b263b3726532713251329271b276768372835382863281322130)) = box12112_28_gram566_run0 := by decide +kernel

private theorem box12112_28_gram566_run : box12112_28_gram565_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b3729362b263b3726532713251329271b276768372835382863281322130) = box12112_28_gram566_run0 :=
  box12112_28_gram566_run0_eq

def box12112_28_gram566 : Tree 12 := .close 21 0x21b7b1a5a1949183b563b263b3729362b263b3726532713251329271b276768372835382863281322130
private theorem box12112_28_gram566_checked : box12112_28_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram565_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram566_run (by decide +kernel)

private def box12112_28_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram565_right.bind (run row12112Orientation.signs 32 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372936290626532b13281327132803270329271a25142109286b376b276a1947683728391837183b263726381638063538293628632813261325132603292712130))).map Grid.toRows)
private def box12112_28_gram567_run0 : Option (Grid 12) := box12112_28_gram567_run0Rows.map Grid.ofRows
private theorem box12112_28_gram567_run0_eq : (box12112_28_gram565_right.bind (run row12112Orientation.signs 32 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372936290626532b13281327132803270329271a25142109286b376b276a1947683728391837183b263726381638063538293628632813261325132603292712130)) = box12112_28_gram567_run0 := by decide +kernel

private def box12112_28_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram567_run0.bind (run row12112Orientation.signs 28 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372))).map Grid.toRows)
private def box12112_28_gram567_run32 : Option (Grid 12) := box12112_28_gram567_run32Rows.map Grid.ofRows
private theorem box12112_28_gram567_run32_eq : (box12112_28_gram567_run0.bind (run row12112Orientation.signs 28 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372)) = box12112_28_gram567_run32 := by decide +kernel

private theorem box12112_28_gram567_run : box12112_28_gram565_right.bind (run row12112Orientation.signs 60 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372936290626532b13281327132803270329271a25142109286b376b276a1947683728391837183b263726381638063538293628632813261325132603292712130) = box12112_28_gram567_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372936290626532b13281327132803270329271a25142109286b376b276a1947683728391837183b263726381638063538293628632813261325132603292712130 box12112_28_gram567_run0_eq (box12112_28_gram567_run32_eq)

def box12112_28_gram567 : Tree 12 := .close 60 0x916464b3b463b372b43272b16481b32143218690b1a5a194b563b263a982b3728491439192719071a251a1949183b263a98251829082b372936290626532b13281327132803270329271a25142109286b376b276a1947683728391837183b263726381638063538293628632813261325132603292712130
private theorem box12112_28_gram567_checked : box12112_28_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram565_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram567_run (by decide +kernel)

def box12112_28_gram565 : Tree 12 := .split 5 0x76838652653272835382 2 3 (68305038111734) box12112_28_gram566 box12112_28_gram567
private theorem box12112_28_gram565_checked : box12112_28_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram565_run box12112_28_gram565_left_eq box12112_28_gram565_right_eq box12112_28_gram566_checked box12112_28_gram567_checked

private def box12112_28_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram564_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b863b563b263b372b263b372b263b376768386326532728353828652))).map Grid.toRows)
private def box12112_28_gram568_run0 : Option (Grid 12) := box12112_28_gram568_run0Rows.map Grid.ofRows
private theorem box12112_28_gram568_run0_eq : (box12112_28_gram564_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b863b563b263b372b263b372b263b376768386326532728353828652)) = box12112_28_gram568_run0 := by decide +kernel

private theorem box12112_28_gram568_run : box12112_28_gram564_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b863b563b263b372b263b372b263b376768386326532728353828652) = box12112_28_gram568_run0 :=
  box12112_28_gram568_run0_eq

private def box12112_28_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram568_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram568_left : Option (Grid 12) := box12112_28_gram568_leftRows.map Grid.ofRows
private theorem box12112_28_gram568_left_eq : splitChild? row12112Orientation.signs box12112_28_gram568_run0 0 0 2 3 (68305038111734) false = box12112_28_gram568_left := by decide +kernel

private def box12112_28_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram568_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram568_right : Option (Grid 12) := box12112_28_gram568_rightRows.map Grid.ofRows
private theorem box12112_28_gram568_right_eq : splitChild? row12112Orientation.signs box12112_28_gram568_run0 0 0 2 3 (68305038111734) true = box12112_28_gram568_right := by decide +kernel

private def box12112_28_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram568_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_28_gram569_run0 : Option (Grid 12) := box12112_28_gram569_run0Rows.map Grid.ofRows
private theorem box12112_28_gram569_run0_eq : (box12112_28_gram568_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_28_gram569_run0 := by decide +kernel

private theorem box12112_28_gram569_run : box12112_28_gram568_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130) = box12112_28_gram569_run0 :=
  box12112_28_gram569_run0_eq

def box12112_28_gram569 : Tree 12 := .close 16 0x825151baa1b5b1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_28_gram569_checked : box12112_28_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram568_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram569_run (by decide +kernel)

private def box12112_28_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram568_right.bind (run row12112Orientation.signs 24 0x91849183845381528461546151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130))).map Grid.toRows)
private def box12112_28_gram570_run0 : Option (Grid 12) := box12112_28_gram570_run0Rows.map Grid.ofRows
private theorem box12112_28_gram570_run0_eq : (box12112_28_gram568_right.bind (run row12112Orientation.signs 24 0x91849183845381528461546151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130)) = box12112_28_gram570_run0 := by decide +kernel

private theorem box12112_28_gram570_run : box12112_28_gram568_right.bind (run row12112Orientation.signs 24 0x91849183845381528461546151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130) = box12112_28_gram570_run0 :=
  box12112_28_gram570_run0_eq

def box12112_28_gram570 : Tree 12 := .close 24 0x91849183845381528461546151bab1a5a194b563538291825182b3729362a15286326532b13281326132513292712130
private theorem box12112_28_gram570_checked : box12112_28_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram568_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram570_run (by decide +kernel)

def box12112_28_gram568 : Tree 12 := .split 17 0xa285a8b5b873b863b563b263b372b263b372b263b376768386326532728353828652 2 3 (68305038111734) box12112_28_gram569 box12112_28_gram570
private theorem box12112_28_gram568_checked : box12112_28_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram568_run box12112_28_gram568_left_eq box12112_28_gram568_right_eq box12112_28_gram569_checked box12112_28_gram570_checked

def box12112_28_gram564 : Tree 12 := .split 4 0x7263b16265326132 2 8 (-107688636678230) box12112_28_gram565 box12112_28_gram568
private theorem box12112_28_gram564_checked : box12112_28_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram564_run box12112_28_gram564_left_eq box12112_28_gram564_right_eq box12112_28_gram565_checked box12112_28_gram568_checked

private def box12112_28_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram563_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132))).map Grid.toRows)
private def box12112_28_gram571_run0 : Option (Grid 12) := box12112_28_gram571_run0Rows.map Grid.ofRows
private theorem box12112_28_gram571_run0_eq : (box12112_28_gram563_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132)) = box12112_28_gram571_run0 := by decide +kernel

private theorem box12112_28_gram571_run : box12112_28_gram563_right.bind (run row12112Orientation.signs 5 0x7263b163865265326132) = box12112_28_gram571_run0 :=
  box12112_28_gram571_run0_eq

private def box12112_28_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram571_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram571_left : Option (Grid 12) := box12112_28_gram571_leftRows.map Grid.ofRows
private theorem box12112_28_gram571_left_eq : splitChild? row12112Orientation.signs box12112_28_gram571_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram571_left := by decide +kernel

private def box12112_28_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram571_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram571_right : Option (Grid 12) := box12112_28_gram571_rightRows.map Grid.ofRows
private theorem box12112_28_gram571_right_eq : splitChild? row12112Orientation.signs box12112_28_gram571_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram571_right := by decide +kernel

private def box12112_28_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram571_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382))).map Grid.toRows)
private def box12112_28_gram572_run0 : Option (Grid 12) := box12112_28_gram572_run0Rows.map Grid.ofRows
private theorem box12112_28_gram572_run0_eq : (box12112_28_gram571_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382)) = box12112_28_gram572_run0 := by decide +kernel

private theorem box12112_28_gram572_run : box12112_28_gram571_left.bind (run row12112Orientation.signs 6 0x768386528152653251325382) = box12112_28_gram572_run0 :=
  box12112_28_gram572_run0_eq

private def box12112_28_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram572_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram572_left : Option (Grid 12) := box12112_28_gram572_leftRows.map Grid.ofRows
private theorem box12112_28_gram572_left_eq : splitChild? row12112Orientation.signs box12112_28_gram572_run0 0 0 2 3 (68305038111734) false = box12112_28_gram572_left := by decide +kernel

private def box12112_28_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram572_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram572_right : Option (Grid 12) := box12112_28_gram572_rightRows.map Grid.ofRows
private theorem box12112_28_gram572_right_eq : splitChild? row12112Orientation.signs box12112_28_gram572_run0 0 0 2 3 (68305038111734) true = box12112_28_gram572_right := by decide +kernel

private def box12112_28_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram572_left.bind (run row12112Orientation.signs 32 0x8641843143212130321061b721b7b1a54285a1949183b563b263b372b1729362653271325132927154614251b276768372837183658253829182518286328132613251322130))).map Grid.toRows)
private def box12112_28_gram573_run0 : Option (Grid 12) := box12112_28_gram573_run0Rows.map Grid.ofRows
private theorem box12112_28_gram573_run0_eq : (box12112_28_gram572_left.bind (run row12112Orientation.signs 32 0x8641843143212130321061b721b7b1a54285a1949183b563b263b372b1729362653271325132927154614251b276768372837183658253829182518286328132613251322130)) = box12112_28_gram573_run0 := by decide +kernel

private def box12112_28_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram573_run0.bind (run row12112Orientation.signs 3 0x864184314321))).map Grid.toRows)
private def box12112_28_gram573_run32 : Option (Grid 12) := box12112_28_gram573_run32Rows.map Grid.ofRows
private theorem box12112_28_gram573_run32_eq : (box12112_28_gram573_run0.bind (run row12112Orientation.signs 3 0x864184314321)) = box12112_28_gram573_run32 := by decide +kernel

private theorem box12112_28_gram573_run : box12112_28_gram572_left.bind (run row12112Orientation.signs 35 0x8641843143212130321061b721b7b1a54285a1949183b563b263b372b1729362653271325132927154614251b276768372837183658253829182518286328132613251322130) = box12112_28_gram573_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x8641843143212130321061b721b7b1a54285a1949183b563b263b372b1729362653271325132927154614251b276768372837183658253829182518286328132613251322130 box12112_28_gram573_run0_eq (box12112_28_gram573_run32_eq)

def box12112_28_gram573 : Tree 12 := .close 35 0x8641843143212130321061b721b7b1a54285a1949183b563b263b372b1729362653271325132927154614251b276768372837183658253829182518286328132613251322130
private theorem box12112_28_gram573_checked : box12112_28_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram573_run (by decide +kernel)

private def box12112_28_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram572_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838173b56371b2a982b372b1727132a2b172b1b1a5a1949183b563b263b372b172936292719183b2635182b372936265328132713251329271b2767683728372638163538286322130))).map Grid.toRows)
private def box12112_28_gram574_run0 : Option (Grid 12) := box12112_28_gram574_run0Rows.map Grid.ofRows
private theorem box12112_28_gram574_run0_eq : (box12112_28_gram572_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838173b56371b2a982b372b1727132a2b172b1b1a5a1949183b563b263b372b172936292719183b2635182b372936265328132713251329271b2767683728372638163538286322130)) = box12112_28_gram574_run0 := by decide +kernel

private def box12112_28_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram574_run0.bind (run row12112Orientation.signs 7 0xb1a5a19491838173b56371b2a982))).map Grid.toRows)
private def box12112_28_gram574_run32 : Option (Grid 12) := box12112_28_gram574_run32Rows.map Grid.ofRows
private theorem box12112_28_gram574_run32_eq : (box12112_28_gram574_run0.bind (run row12112Orientation.signs 7 0xb1a5a19491838173b56371b2a982)) = box12112_28_gram574_run32 := by decide +kernel

private theorem box12112_28_gram574_run : box12112_28_gram572_right.bind (run row12112Orientation.signs 39 0xb1a5a19491838173b56371b2a982b372b1727132a2b172b1b1a5a1949183b563b263b372b172936292719183b2635182b372936265328132713251329271b2767683728372638163538286322130) = box12112_28_gram574_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a5a19491838173b56371b2a982b372b1727132a2b172b1b1a5a1949183b563b263b372b172936292719183b2635182b372936265328132713251329271b2767683728372638163538286322130 box12112_28_gram574_run0_eq (box12112_28_gram574_run32_eq)

def box12112_28_gram574 : Tree 12 := .close 39 0xb1a5a19491838173b56371b2a982b372b1727132a2b172b1b1a5a1949183b563b263b372b172936292719183b2635182b372936265328132713251329271b2767683728372638163538286322130
private theorem box12112_28_gram574_checked : box12112_28_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram574_run (by decide +kernel)

def box12112_28_gram572 : Tree 12 := .split 6 0x768386528152653251325382 2 3 (68305038111734) box12112_28_gram573 box12112_28_gram574
private theorem box12112_28_gram572_checked : box12112_28_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram572_run box12112_28_gram572_left_eq box12112_28_gram572_right_eq box12112_28_gram573_checked box12112_28_gram574_checked

private def box12112_28_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram571_right.bind (run row12112Orientation.signs 17 0xb263b372a285a8b5b873b863b563b263b3726532b263b372b2767683728353828632))).map Grid.toRows)
private def box12112_28_gram575_run0 : Option (Grid 12) := box12112_28_gram575_run0Rows.map Grid.ofRows
private theorem box12112_28_gram575_run0_eq : (box12112_28_gram571_right.bind (run row12112Orientation.signs 17 0xb263b372a285a8b5b873b863b563b263b3726532b263b372b2767683728353828632)) = box12112_28_gram575_run0 := by decide +kernel

private theorem box12112_28_gram575_run : box12112_28_gram571_right.bind (run row12112Orientation.signs 17 0xb263b372a285a8b5b873b863b563b263b3726532b263b372b2767683728353828632) = box12112_28_gram575_run0 :=
  box12112_28_gram575_run0_eq

private def box12112_28_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram575_run0 0 0 2 3 (68305038111734) false).map Grid.toRows)
private def box12112_28_gram575_left : Option (Grid 12) := box12112_28_gram575_leftRows.map Grid.ofRows
private theorem box12112_28_gram575_left_eq : splitChild? row12112Orientation.signs box12112_28_gram575_run0 0 0 2 3 (68305038111734) false = box12112_28_gram575_left := by decide +kernel

private def box12112_28_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram575_run0 0 0 2 3 (68305038111734) true).map Grid.toRows)
private def box12112_28_gram575_right : Option (Grid 12) := box12112_28_gram575_rightRows.map Grid.ofRows
private theorem box12112_28_gram575_right_eq : splitChild? row12112Orientation.signs box12112_28_gram575_run0 0 0 2 3 (68305038111734) true = box12112_28_gram575_right := by decide +kernel

private def box12112_28_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram575_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_28_gram576_run0 : Option (Grid 12) := box12112_28_gram576_run0Rows.map Grid.ofRows
private theorem box12112_28_gram576_run0_eq : (box12112_28_gram575_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130)) = box12112_28_gram576_run0 := by decide +kernel

private theorem box12112_28_gram576_run : box12112_28_gram575_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130) = box12112_28_gram576_run0 :=
  box12112_28_gram576_run0_eq

def box12112_28_gram576 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2635382918251826532b132813251322130
private theorem box12112_28_gram576_checked : box12112_28_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram576_run (by decide +kernel)

private def box12112_28_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram575_right.bind (run row12112Orientation.signs 26 0x854242b18461546184518251425151ba54969586a1b5b1a5a194b563b263538291825182b372a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram577_run0 : Option (Grid 12) := box12112_28_gram577_run0Rows.map Grid.ofRows
private theorem box12112_28_gram577_run0_eq : (box12112_28_gram575_right.bind (run row12112Orientation.signs 26 0x854242b18461546184518251425151ba54969586a1b5b1a5a194b563b263538291825182b372a1526532b1328132613251322130)) = box12112_28_gram577_run0 := by decide +kernel

private theorem box12112_28_gram577_run : box12112_28_gram575_right.bind (run row12112Orientation.signs 26 0x854242b18461546184518251425151ba54969586a1b5b1a5a194b563b263538291825182b372a1526532b1328132613251322130) = box12112_28_gram577_run0 :=
  box12112_28_gram577_run0_eq

def box12112_28_gram577 : Tree 12 := .close 26 0x854242b18461546184518251425151ba54969586a1b5b1a5a194b563b263538291825182b372a1526532b1328132613251322130
private theorem box12112_28_gram577_checked : box12112_28_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram577_run (by decide +kernel)

def box12112_28_gram575 : Tree 12 := .split 17 0xb263b372a285a8b5b873b863b563b263b3726532b263b372b2767683728353828632 2 3 (68305038111734) box12112_28_gram576 box12112_28_gram577
private theorem box12112_28_gram575_checked : box12112_28_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram575_run box12112_28_gram575_left_eq box12112_28_gram575_right_eq box12112_28_gram576_checked box12112_28_gram577_checked

def box12112_28_gram571 : Tree 12 := .split 5 0x7263b163865265326132 2 8 (-107688636678230) box12112_28_gram572 box12112_28_gram575
private theorem box12112_28_gram571_checked : box12112_28_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram571_run box12112_28_gram571_left_eq box12112_28_gram571_right_eq box12112_28_gram572_checked box12112_28_gram575_checked

def box12112_28_gram563 : Tree 12 := .split 1 0x2130 3 6 (9193845359897) box12112_28_gram564 box12112_28_gram571
private theorem box12112_28_gram563_checked : box12112_28_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram563_run box12112_28_gram563_left_eq box12112_28_gram563_right_eq box12112_28_gram564_checked box12112_28_gram571_checked

private def box12112_28_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram562_right.bind (run row12112Orientation.signs 10 0x9271918393629271728372634253813251322130))).map Grid.toRows)
private def box12112_28_gram578_run0 : Option (Grid 12) := box12112_28_gram578_run0Rows.map Grid.ofRows
private theorem box12112_28_gram578_run0_eq : (box12112_28_gram562_right.bind (run row12112Orientation.signs 10 0x9271918393629271728372634253813251322130)) = box12112_28_gram578_run0 := by decide +kernel

private theorem box12112_28_gram578_run : box12112_28_gram562_right.bind (run row12112Orientation.signs 10 0x9271918393629271728372634253813251322130) = box12112_28_gram578_run0 :=
  box12112_28_gram578_run0_eq

private def box12112_28_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram578_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram578_left : Option (Grid 12) := box12112_28_gram578_leftRows.map Grid.ofRows
private theorem box12112_28_gram578_left_eq : splitChild? row12112Orientation.signs box12112_28_gram578_run0 0 0 3 6 (9193845359897) false = box12112_28_gram578_left := by decide +kernel

private def box12112_28_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram578_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram578_right : Option (Grid 12) := box12112_28_gram578_rightRows.map Grid.ofRows
private theorem box12112_28_gram578_right_eq : splitChild? row12112Orientation.signs box12112_28_gram578_run0 0 0 3 6 (9193845359897) true = box12112_28_gram578_right := by decide +kernel

private def box12112_28_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram578_left.bind (run row12112Orientation.signs 5 0x76838673906286326032))).map Grid.toRows)
private def box12112_28_gram579_run0 : Option (Grid 12) := box12112_28_gram579_run0Rows.map Grid.ofRows
private theorem box12112_28_gram579_run0_eq : (box12112_28_gram578_left.bind (run row12112Orientation.signs 5 0x76838673906286326032)) = box12112_28_gram579_run0 := by decide +kernel

private theorem box12112_28_gram579_run : box12112_28_gram578_left.bind (run row12112Orientation.signs 5 0x76838673906286326032) = box12112_28_gram579_run0 :=
  box12112_28_gram579_run0_eq

private def box12112_28_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram579_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram579_left : Option (Grid 12) := box12112_28_gram579_leftRows.map Grid.ofRows
private theorem box12112_28_gram579_left_eq : splitChild? row12112Orientation.signs box12112_28_gram579_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram579_left := by decide +kernel

private def box12112_28_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram579_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram579_right : Option (Grid 12) := box12112_28_gram579_rightRows.map Grid.ofRows
private theorem box12112_28_gram579_right_eq : splitChild? row12112Orientation.signs box12112_28_gram579_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram579_right := by decide +kernel

private def box12112_28_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram579_left.bind (run row12112Orientation.signs 5 0x90717063768372838632))).map Grid.toRows)
private def box12112_28_gram580_run0 : Option (Grid 12) := box12112_28_gram580_run0Rows.map Grid.ofRows
private theorem box12112_28_gram580_run0_eq : (box12112_28_gram579_left.bind (run row12112Orientation.signs 5 0x90717063768372838632)) = box12112_28_gram580_run0 := by decide +kernel

private theorem box12112_28_gram580_run : box12112_28_gram579_left.bind (run row12112Orientation.signs 5 0x90717063768372838632) = box12112_28_gram580_run0 :=
  box12112_28_gram580_run0_eq

private def box12112_28_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram580_run0 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram580_left : Option (Grid 12) := box12112_28_gram580_leftRows.map Grid.ofRows
private theorem box12112_28_gram580_left_eq : splitChild? row12112Orientation.signs box12112_28_gram580_run0 0 0 2 3 (84115708452944) false = box12112_28_gram580_left := by decide +kernel

private def box12112_28_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram580_run0 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram580_right : Option (Grid 12) := box12112_28_gram580_rightRows.map Grid.ofRows
private theorem box12112_28_gram580_right_eq : splitChild? row12112Orientation.signs box12112_28_gram580_run0 0 0 2 3 (84115708452944) true = box12112_28_gram580_right := by decide +kernel

private def box12112_28_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram580_left.bind (run row12112Orientation.signs 18 0x619881969183816386929362927192869183718386909062815281326132513260322130))).map Grid.toRows)
private def box12112_28_gram581_run0 : Option (Grid 12) := box12112_28_gram581_run0Rows.map Grid.ofRows
private theorem box12112_28_gram581_run0_eq : (box12112_28_gram580_left.bind (run row12112Orientation.signs 18 0x619881969183816386929362927192869183718386909062815281326132513260322130)) = box12112_28_gram581_run0 := by decide +kernel

private theorem box12112_28_gram581_run : box12112_28_gram580_left.bind (run row12112Orientation.signs 18 0x619881969183816386929362927192869183718386909062815281326132513260322130) = box12112_28_gram581_run0 :=
  box12112_28_gram581_run0_eq

def box12112_28_gram581 : Tree 12 := .close 18 0x619881969183816386929362927192869183718386909062815281326132513260322130
private theorem box12112_28_gram581_checked : box12112_28_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram581_run (by decide +kernel)

private def box12112_28_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram580_right.bind (run row12112Orientation.signs 4 0x8296928686329271))).map Grid.toRows)
private def box12112_28_gram582_run0 : Option (Grid 12) := box12112_28_gram582_run0Rows.map Grid.ofRows
private theorem box12112_28_gram582_run0_eq : (box12112_28_gram580_right.bind (run row12112Orientation.signs 4 0x8296928686329271)) = box12112_28_gram582_run0 := by decide +kernel

private theorem box12112_28_gram582_run : box12112_28_gram580_right.bind (run row12112Orientation.signs 4 0x8296928686329271) = box12112_28_gram582_run0 :=
  box12112_28_gram582_run0_eq

def box12112_28_gram582 : Tree 12 := .close 4 0x8296928686329271
private theorem box12112_28_gram582_checked : box12112_28_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram582_run (by decide +kernel)

def box12112_28_gram580 : Tree 12 := .split 5 0x90717063768372838632 2 3 (84115708452944) box12112_28_gram581 box12112_28_gram582
private theorem box12112_28_gram580_checked : box12112_28_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram580_run box12112_28_gram580_left_eq box12112_28_gram580_right_eq box12112_28_gram581_checked box12112_28_gram582_checked

private theorem box12112_28_gram583_run : box12112_28_gram579_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram579_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram579_right

private def box12112_28_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram579_right 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram583_left : Option (Grid 12) := box12112_28_gram583_leftRows.map Grid.ofRows
private theorem box12112_28_gram583_left_eq : splitChild? row12112Orientation.signs box12112_28_gram579_right 0 0 2 3 (84115708452944) false = box12112_28_gram583_left := by decide +kernel

private def box12112_28_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram579_right 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram583_right : Option (Grid 12) := box12112_28_gram583_rightRows.map Grid.ofRows
private theorem box12112_28_gram583_right_eq : splitChild? row12112Orientation.signs box12112_28_gram579_right 0 0 2 3 (84115708452944) true = box12112_28_gram583_right := by decide +kernel

private def box12112_28_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram583_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9826582b372b17293629271a251a821a194b263a9829182b3729271a2519286b2635182b372b162863281327132a19472839183b263538293628652815265328132613251322130))).map Grid.toRows)
private def box12112_28_gram584_run0 : Option (Grid 12) := box12112_28_gram584_run0Rows.map Grid.ofRows
private theorem box12112_28_gram584_run0_eq : (box12112_28_gram583_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563a9826582b372b17293629271a251a821a194b263a9829182b3729271a2519286b2635182b372b162863281327132a19472839183b263538293628652815265328132613251322130)) = box12112_28_gram584_run0 := by decide +kernel

private def box12112_28_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram584_run0.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563a9826582b372b172))).map Grid.toRows)
private def box12112_28_gram584_run32 : Option (Grid 12) := box12112_28_gram584_run32Rows.map Grid.ofRows
private theorem box12112_28_gram584_run32_eq : (box12112_28_gram584_run0.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563a9826582b372b172)) = box12112_28_gram584_run32 := by decide +kernel

private theorem box12112_28_gram584_run : box12112_28_gram583_left.bind (run row12112Orientation.signs 40 0xb1a5a1949183b563a9826582b372b17293629271a251a821a194b263a9829182b3729271a2519286b2635182b372b162863281327132a19472839183b263538293628652815265328132613251322130) = box12112_28_gram584_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a1949183b563a9826582b372b17293629271a251a821a194b263a9829182b3729271a2519286b2635182b372b162863281327132a19472839183b263538293628652815265328132613251322130 box12112_28_gram584_run0_eq (box12112_28_gram584_run32_eq)

def box12112_28_gram584 : Tree 12 := .close 40 0xb1a5a1949183b563a9826582b372b17293629271a251a821a194b263a9829182b3729271a2519286b2635182b372b162863281327132a19472839183b263538293628652815265328132613251322130
private theorem box12112_28_gram584_checked : box12112_28_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram584_run (by decide +kernel)

private def box12112_28_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram583_right.bind (run row12112Orientation.signs 32 0x63106198819691838163938293628690928690658063958265829271907186909286918371838163806390719031869091837063938293629062907192867683728391837063936286326532813261326032503292712130))).map Grid.toRows)
private def box12112_28_gram585_run0 : Option (Grid 12) := box12112_28_gram585_run0Rows.map Grid.ofRows
private theorem box12112_28_gram585_run0_eq : (box12112_28_gram583_right.bind (run row12112Orientation.signs 32 0x63106198819691838163938293628690928690658063958265829271907186909286918371838163806390719031869091837063938293629062907192867683728391837063936286326532813261326032503292712130)) = box12112_28_gram585_run0 := by decide +kernel

private def box12112_28_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram585_run0.bind (run row12112Orientation.signs 12 0x631061988196918381639382936286909286906580639582))).map Grid.toRows)
private def box12112_28_gram585_run32 : Option (Grid 12) := box12112_28_gram585_run32Rows.map Grid.ofRows
private theorem box12112_28_gram585_run32_eq : (box12112_28_gram585_run0.bind (run row12112Orientation.signs 12 0x631061988196918381639382936286909286906580639582)) = box12112_28_gram585_run32 := by decide +kernel

private theorem box12112_28_gram585_run : box12112_28_gram583_right.bind (run row12112Orientation.signs 44 0x63106198819691838163938293628690928690658063958265829271907186909286918371838163806390719031869091837063938293629062907192867683728391837063936286326532813261326032503292712130) = box12112_28_gram585_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x63106198819691838163938293628690928690658063958265829271907186909286918371838163806390719031869091837063938293629062907192867683728391837063936286326532813261326032503292712130 box12112_28_gram585_run0_eq (box12112_28_gram585_run32_eq)

def box12112_28_gram585 : Tree 12 := .close 44 0x63106198819691838163938293628690928690658063958265829271907186909286918371838163806390719031869091837063938293629062907192867683728391837063936286326532813261326032503292712130
private theorem box12112_28_gram585_checked : box12112_28_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram585_run (by decide +kernel)

def box12112_28_gram583 : Tree 12 := .split 0 0x0 2 3 (84115708452944) box12112_28_gram584 box12112_28_gram585
private theorem box12112_28_gram583_checked : box12112_28_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram583_run box12112_28_gram583_left_eq box12112_28_gram583_right_eq box12112_28_gram584_checked box12112_28_gram585_checked

def box12112_28_gram579 : Tree 12 := .split 5 0x76838673906286326032 2 8 (-107688636678230) box12112_28_gram580 box12112_28_gram583
private theorem box12112_28_gram579_checked : box12112_28_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram579_run box12112_28_gram579_left_eq box12112_28_gram579_right_eq box12112_28_gram580_checked box12112_28_gram583_checked

private def box12112_28_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram578_right.bind (run row12112Orientation.signs 4 0x9021867393626032))).map Grid.toRows)
private def box12112_28_gram586_run0 : Option (Grid 12) := box12112_28_gram586_run0Rows.map Grid.ofRows
private theorem box12112_28_gram586_run0_eq : (box12112_28_gram578_right.bind (run row12112Orientation.signs 4 0x9021867393626032)) = box12112_28_gram586_run0 := by decide +kernel

private theorem box12112_28_gram586_run : box12112_28_gram578_right.bind (run row12112Orientation.signs 4 0x9021867393626032) = box12112_28_gram586_run0 :=
  box12112_28_gram586_run0_eq

private def box12112_28_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram586_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram586_left : Option (Grid 12) := box12112_28_gram586_leftRows.map Grid.ofRows
private theorem box12112_28_gram586_left_eq : splitChild? row12112Orientation.signs box12112_28_gram586_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram586_left := by decide +kernel

private def box12112_28_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram586_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram586_right : Option (Grid 12) := box12112_28_gram586_rightRows.map Grid.ofRows
private theorem box12112_28_gram586_right_eq : splitChild? row12112Orientation.signs box12112_28_gram586_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram586_right := by decide +kernel

private def box12112_28_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram586_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132))).map Grid.toRows)
private def box12112_28_gram587_run0 : Option (Grid 12) := box12112_28_gram587_run0Rows.map Grid.ofRows
private theorem box12112_28_gram587_run0_eq : (box12112_28_gram586_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132)) = box12112_28_gram587_run0 := by decide +kernel

private theorem box12112_28_gram587_run : box12112_28_gram586_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132) = box12112_28_gram587_run0 :=
  box12112_28_gram587_run0_eq

private def box12112_28_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram587_run0 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram587_left : Option (Grid 12) := box12112_28_gram587_leftRows.map Grid.ofRows
private theorem box12112_28_gram587_left_eq : splitChild? row12112Orientation.signs box12112_28_gram587_run0 0 0 2 3 (84115708452944) false = box12112_28_gram587_left := by decide +kernel

private def box12112_28_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram587_run0 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram587_right : Option (Grid 12) := box12112_28_gram587_rightRows.map Grid.ofRows
private theorem box12112_28_gram587_right_eq : splitChild? row12112Orientation.signs box12112_28_gram587_run0 0 0 2 3 (84115708452944) true = box12112_28_gram587_right := by decide +kernel

private def box12112_28_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram587_left.bind (run row12112Orientation.signs 24 0x619464304031432143919183816393629271869042107285728391837183936290628152813261325132603275212130))).map Grid.toRows)
private def box12112_28_gram588_run0 : Option (Grid 12) := box12112_28_gram588_run0Rows.map Grid.ofRows
private theorem box12112_28_gram588_run0_eq : (box12112_28_gram587_left.bind (run row12112Orientation.signs 24 0x619464304031432143919183816393629271869042107285728391837183936290628152813261325132603275212130)) = box12112_28_gram588_run0 := by decide +kernel

private theorem box12112_28_gram588_run : box12112_28_gram587_left.bind (run row12112Orientation.signs 24 0x619464304031432143919183816393629271869042107285728391837183936290628152813261325132603275212130) = box12112_28_gram588_run0 :=
  box12112_28_gram588_run0_eq

def box12112_28_gram588 : Tree 12 := .close 24 0x619464304031432143919183816393629271869042107285728391837183936290628152813261325132603275212130
private theorem box12112_28_gram588_checked : box12112_28_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram588_run (by decide +kernel)

private def box12112_28_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram587_right.bind (run row12112Orientation.signs 17 0x98628632927186908296928672857283918371839062863281326032927175212130))).map Grid.toRows)
private def box12112_28_gram589_run0 : Option (Grid 12) := box12112_28_gram589_run0Rows.map Grid.ofRows
private theorem box12112_28_gram589_run0_eq : (box12112_28_gram587_right.bind (run row12112Orientation.signs 17 0x98628632927186908296928672857283918371839062863281326032927175212130)) = box12112_28_gram589_run0 := by decide +kernel

private theorem box12112_28_gram589_run : box12112_28_gram587_right.bind (run row12112Orientation.signs 17 0x98628632927186908296928672857283918371839062863281326032927175212130) = box12112_28_gram589_run0 :=
  box12112_28_gram589_run0_eq

def box12112_28_gram589 : Tree 12 := .close 17 0x98628632927186908296928672857283918371839062863281326032927175212130
private theorem box12112_28_gram589_checked : box12112_28_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram589_run (by decide +kernel)

def box12112_28_gram587 : Tree 12 := .split 7 0x9071706376837283918386328132 2 3 (84115708452944) box12112_28_gram588 box12112_28_gram589
private theorem box12112_28_gram587_checked : box12112_28_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram587_run box12112_28_gram587_left_eq box12112_28_gram587_right_eq box12112_28_gram588_checked box12112_28_gram589_checked

private theorem box12112_28_gram590_run : box12112_28_gram586_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram586_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram586_right

private def box12112_28_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram586_right 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram590_left : Option (Grid 12) := box12112_28_gram590_leftRows.map Grid.ofRows
private theorem box12112_28_gram590_left_eq : splitChild? row12112Orientation.signs box12112_28_gram586_right 0 0 2 3 (84115708452944) false = box12112_28_gram590_left := by decide +kernel

private def box12112_28_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram586_right 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram590_right : Option (Grid 12) := box12112_28_gram590_rightRows.map Grid.ofRows
private theorem box12112_28_gram590_right_eq : splitChild? row12112Orientation.signs box12112_28_gram586_right 0 0 2 3 (84115708452944) true = box12112_28_gram590_right := by decide +kernel

private def box12112_28_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram590_left.bind (run row12112Orientation.signs 32 0x5283532151bab1a5b563a182b372b172a8b5b873b563b263b372a251b2635182b372653281327132a19472839183b26353829362b162815281326132513292712130))).map Grid.toRows)
private def box12112_28_gram591_run0 : Option (Grid 12) := box12112_28_gram591_run0Rows.map Grid.ofRows
private theorem box12112_28_gram591_run0_eq : (box12112_28_gram590_left.bind (run row12112Orientation.signs 32 0x5283532151bab1a5b563a182b372b172a8b5b873b563b263b372a251b2635182b372653281327132a19472839183b26353829362b162815281326132513292712130)) = box12112_28_gram591_run0 := by decide +kernel

private def box12112_28_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram591_run0.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_28_gram591_run32 : Option (Grid 12) := box12112_28_gram591_run32Rows.map Grid.ofRows
private theorem box12112_28_gram591_run32_eq : (box12112_28_gram591_run0.bind (run row12112Orientation.signs 1 0x5283)) = box12112_28_gram591_run32 := by decide +kernel

private theorem box12112_28_gram591_run : box12112_28_gram590_left.bind (run row12112Orientation.signs 33 0x5283532151bab1a5b563a182b372b172a8b5b873b563b263b372a251b2635182b372653281327132a19472839183b26353829362b162815281326132513292712130) = box12112_28_gram591_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x5283532151bab1a5b563a182b372b172a8b5b873b563b263b372a251b2635182b372653281327132a19472839183b26353829362b162815281326132513292712130 box12112_28_gram591_run0_eq (box12112_28_gram591_run32_eq)

def box12112_28_gram591 : Tree 12 := .close 33 0x5283532151bab1a5b563a182b372b172a8b5b873b563b263b372a251b2635182b372653281327132a19472839183b26353829362b162815281326132513292712130
private theorem box12112_28_gram591_checked : box12112_28_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram590_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram591_run (by decide +kernel)

private def box12112_28_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram590_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062928676837183816386328690b387906292719071928691837183816380638690b860b063907170637632728391839362b1629062863281326132513260322130))).map Grid.toRows)
private def box12112_28_gram592_run0 : Option (Grid 12) := box12112_28_gram592_run0Rows.map Grid.ofRows
private theorem box12112_28_gram592_run0_eq : (box12112_28_gram590_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062928676837183816386328690b387906292719071928691837183816380638690b860b063907170637632728391839362b1629062863281326132513260322130)) = box12112_28_gram592_run0 := by decide +kernel

private def box12112_28_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram592_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062))).map Grid.toRows)
private def box12112_28_gram592_run32 : Option (Grid 12) := box12112_28_gram592_run32Rows.map Grid.ofRows
private theorem box12112_28_gram592_run32_eq : (box12112_28_gram592_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062)) = box12112_28_gram592_run32 := by decide +kernel

private def box12112_28_gram592_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram592_run32.bind (run row12112Orientation.signs 31 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382))).map Grid.toRows)
private def box12112_28_gram592_run64 : Option (Grid 12) := box12112_28_gram592_run64Rows.map Grid.ofRows
private theorem box12112_28_gram592_run64_eq : (box12112_28_gram592_run32.bind (run row12112Orientation.signs 31 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382)) = box12112_28_gram592_run64 := by decide +kernel

private theorem box12112_28_gram592_run : box12112_28_gram590_right.bind (run row12112Orientation.signs 95 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062928676837183816386328690b387906292719071928691837183816380638690b860b063907170637632728391839362b1629062863281326132513260322130) = box12112_28_gram592_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062928676837183816386328690b387906292719071928691837183816380638690b860b063907170637632728391839362b1629062863281326132513260322130 box12112_28_gram592_run0_eq (run_from_eq row12112Orientation.signs 32 31 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062 box12112_28_gram592_run32_eq (box12112_28_gram592_run64_eq))

private def box12112_28_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram592_run64 0 0 3 6 (15074752960754) false).map Grid.toRows)
private def box12112_28_gram592_left : Option (Grid 12) := box12112_28_gram592_leftRows.map Grid.ofRows
private theorem box12112_28_gram592_left_eq : splitChild? row12112Orientation.signs box12112_28_gram592_run64 0 0 3 6 (15074752960754) false = box12112_28_gram592_left := by decide +kernel

private def box12112_28_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram592_run64 0 0 3 6 (15074752960754) true).map Grid.toRows)
private def box12112_28_gram592_right : Option (Grid 12) := box12112_28_gram592_rightRows.map Grid.ofRows
private theorem box12112_28_gram592_right_eq : splitChild? row12112Orientation.signs box12112_28_gram592_run64 0 0 3 6 (15074752960754) true = box12112_28_gram592_right := by decide +kernel

private def box12112_28_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram592_left.bind (run row12112Orientation.signs 9 0xb164b463b172b43261326491648143216480))).map Grid.toRows)
private def box12112_28_gram593_run0 : Option (Grid 12) := box12112_28_gram593_run0Rows.map Grid.ofRows
private theorem box12112_28_gram593_run0_eq : (box12112_28_gram592_left.bind (run row12112Orientation.signs 9 0xb164b463b172b43261326491648143216480)) = box12112_28_gram593_run0 := by decide +kernel

private theorem box12112_28_gram593_run : box12112_28_gram592_left.bind (run row12112Orientation.signs 9 0xb164b463b172b43261326491648143216480) = box12112_28_gram593_run0 :=
  box12112_28_gram593_run0_eq

def box12112_28_gram593 : Tree 12 := .close 9 0xb164b463b172b43261326491648143216480
private theorem box12112_28_gram593_checked : box12112_28_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram592_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram593_run (by decide +kernel)

private def box12112_28_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram592_right.bind (run row12112Orientation.signs 11 0xb164b463b372b172b432613264916481432164804210))).map Grid.toRows)
private def box12112_28_gram594_run0 : Option (Grid 12) := box12112_28_gram594_run0Rows.map Grid.ofRows
private theorem box12112_28_gram594_run0_eq : (box12112_28_gram592_right.bind (run row12112Orientation.signs 11 0xb164b463b372b172b432613264916481432164804210)) = box12112_28_gram594_run0 := by decide +kernel

private theorem box12112_28_gram594_run : box12112_28_gram592_right.bind (run row12112Orientation.signs 11 0xb164b463b372b172b432613264916481432164804210) = box12112_28_gram594_run0 :=
  box12112_28_gram594_run0_eq

def box12112_28_gram594 : Tree 12 := .close 11 0xb164b463b372b172b432613264916481432164804210
private theorem box12112_28_gram594_checked : box12112_28_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram594_run (by decide +kernel)

def box12112_28_gram592 : Tree 12 := .split 95 0xb1a4a1949183b263a9829382b3729362b432849143919271a25140319286a1949183b263a982b37293624391a251869042109286a194b2638063a9829382b372906292719071a2514251403186909286a1947183b26380635182b37281324391907186908173b2638063b37271327032907172839183b263726393629062928676837183816386328690b387906292719071928691837183816380638690b860b063907170637632728391839362b1629062863281326132513260322130 3 6 (15074752960754) box12112_28_gram593 box12112_28_gram594
private theorem box12112_28_gram592_checked : box12112_28_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram592_run box12112_28_gram592_left_eq box12112_28_gram592_right_eq box12112_28_gram593_checked box12112_28_gram594_checked

def box12112_28_gram590 : Tree 12 := .split 0 0x0 2 3 (84115708452944) box12112_28_gram591 box12112_28_gram592
private theorem box12112_28_gram590_checked : box12112_28_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram586_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram590_run box12112_28_gram590_left_eq box12112_28_gram590_right_eq box12112_28_gram591_checked box12112_28_gram592_checked

def box12112_28_gram586 : Tree 12 := .split 4 0x9021867393626032 2 8 (-107688636678230) box12112_28_gram587 box12112_28_gram590
private theorem box12112_28_gram586_checked : box12112_28_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram586_run box12112_28_gram586_left_eq box12112_28_gram586_right_eq box12112_28_gram587_checked box12112_28_gram590_checked

def box12112_28_gram578 : Tree 12 := .split 10 0x9271918393629271728372634253813251322130 3 6 (9193845359897) box12112_28_gram579 box12112_28_gram586
private theorem box12112_28_gram578_checked : box12112_28_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram562_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram578_run box12112_28_gram578_left_eq box12112_28_gram578_right_eq box12112_28_gram579_checked box12112_28_gram586_checked

def box12112_28_gram562 : Tree 12 := .split 0 0x0 2 3 (76210373282339) box12112_28_gram563 box12112_28_gram578
theorem box12112_28_gram562_checked : box12112_28_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram562_run box12112_28_gram562_left_eq box12112_28_gram562_right_eq box12112_28_gram563_checked box12112_28_gram578_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
