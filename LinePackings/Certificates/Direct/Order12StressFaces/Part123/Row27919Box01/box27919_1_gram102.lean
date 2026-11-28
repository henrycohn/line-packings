module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

/-! # Gram checks for row 27919 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_1_gram102_run : box27919_1_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram26_right

private def box27919_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram26_right 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27919_1_gram102_left : Option (Grid 12) := box27919_1_gram102_leftRows.map Grid.ofRows
private theorem box27919_1_gram102_left_eq : splitChild? row27919Orientation.signs box27919_1_gram26_right 0 0 1 7 (-62142239410325) false = box27919_1_gram102_left := by decide +kernel

private def box27919_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram26_right 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27919_1_gram102_right : Option (Grid 12) := box27919_1_gram102_rightRows.map Grid.ofRows
private theorem box27919_1_gram102_right_eq : splitChild? row27919Orientation.signs box27919_1_gram26_right 0 0 1 7 (-62142239410325) true = box27919_1_gram102_right := by decide +kernel

private def box27919_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram102_left.bind (run row27919Orientation.signs 15 0x321021303210987597839853975373212130321085412130547182713271))).map Grid.toRows)
private def box27919_1_gram103_run0 : Option (Grid 12) := box27919_1_gram103_run0Rows.map Grid.ofRows
private theorem box27919_1_gram103_run0_eq : (box27919_1_gram102_left.bind (run row27919Orientation.signs 15 0x321021303210987597839853975373212130321085412130547182713271)) = box27919_1_gram103_run0 := by decide +kernel

private theorem box27919_1_gram103_run : box27919_1_gram102_left.bind (run row27919Orientation.signs 15 0x321021303210987597839853975373212130321085412130547182713271) = box27919_1_gram103_run0 :=
  box27919_1_gram103_run0_eq

private def box27919_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram103_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27919_1_gram103_left : Option (Grid 12) := box27919_1_gram103_leftRows.map Grid.ofRows
private theorem box27919_1_gram103_left_eq : splitChild? row27919Orientation.signs box27919_1_gram103_run0 0 0 1 7 (-85872992000668) false = box27919_1_gram103_left := by decide +kernel

private def box27919_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram103_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27919_1_gram103_right : Option (Grid 12) := box27919_1_gram103_rightRows.map Grid.ofRows
private theorem box27919_1_gram103_right_eq : splitChild? row27919Orientation.signs box27919_1_gram103_run0 0 0 1 7 (-85872992000668) true = box27919_1_gram103_right := by decide +kernel

private def box27919_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram103_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_1_gram104_run0 : Option (Grid 12) := box27919_1_gram104_run0Rows.map Grid.ofRows
private theorem box27919_1_gram104_run0_eq : (box27919_1_gram103_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_1_gram104_run0 := by decide +kernel

private theorem box27919_1_gram104_run : box27919_1_gram103_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_1_gram104_run0 :=
  box27919_1_gram104_run0_eq

def box27919_1_gram104 : Tree 12 := .close 1 0x3271
private theorem box27919_1_gram104_checked : box27919_1_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram103_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram104_run (by decide +kernel)

private def box27919_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram103_right.bind (run row27919Orientation.signs 2 0x97837321))).map Grid.toRows)
private def box27919_1_gram105_run0 : Option (Grid 12) := box27919_1_gram105_run0Rows.map Grid.ofRows
private theorem box27919_1_gram105_run0_eq : (box27919_1_gram103_right.bind (run row27919Orientation.signs 2 0x97837321)) = box27919_1_gram105_run0 := by decide +kernel

private theorem box27919_1_gram105_run : box27919_1_gram103_right.bind (run row27919Orientation.signs 2 0x97837321) = box27919_1_gram105_run0 :=
  box27919_1_gram105_run0_eq

private def box27919_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram105_run0 0 0 3 7 (132174061518302) false).map Grid.toRows)
private def box27919_1_gram105_left : Option (Grid 12) := box27919_1_gram105_leftRows.map Grid.ofRows
private theorem box27919_1_gram105_left_eq : splitChild? row27919Orientation.signs box27919_1_gram105_run0 0 0 3 7 (132174061518302) false = box27919_1_gram105_left := by decide +kernel

private def box27919_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram105_run0 0 0 3 7 (132174061518302) true).map Grid.toRows)
private def box27919_1_gram105_right : Option (Grid 12) := box27919_1_gram105_rightRows.map Grid.ofRows
private theorem box27919_1_gram105_right_eq : splitChild? row27919Orientation.signs box27919_1_gram105_run0 0 0 3 7 (132174061518302) true = box27919_1_gram105_right := by decide +kernel

private def box27919_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram105_left.bind (run row27919Orientation.signs 15 0x312021b6b175b75361826152b39781939173b75365829175978398738273))).map Grid.toRows)
private def box27919_1_gram106_run0 : Option (Grid 12) := box27919_1_gram106_run0Rows.map Grid.ofRows
private theorem box27919_1_gram106_run0_eq : (box27919_1_gram105_left.bind (run row27919Orientation.signs 15 0x312021b6b175b75361826152b39781939173b75365829175978398738273)) = box27919_1_gram106_run0 := by decide +kernel

private theorem box27919_1_gram106_run : box27919_1_gram105_left.bind (run row27919Orientation.signs 15 0x312021b6b175b75361826152b39781939173b75365829175978398738273) = box27919_1_gram106_run0 :=
  box27919_1_gram106_run0_eq

def box27919_1_gram106 : Tree 12 := .close 15 0x312021b6b175b75361826152b39781939173b75365829175978398738273
private theorem box27919_1_gram106_checked : box27919_1_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram106_run (by decide +kernel)

private def box27919_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram105_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_1_gram107_run0 : Option (Grid 12) := box27919_1_gram107_run0Rows.map Grid.ofRows
private theorem box27919_1_gram107_run0_eq : (box27919_1_gram105_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_1_gram107_run0 := by decide +kernel

private theorem box27919_1_gram107_run : box27919_1_gram105_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_1_gram107_run0 :=
  box27919_1_gram107_run0_eq

def box27919_1_gram107 : Tree 12 := .close 3 0x321021733271
private theorem box27919_1_gram107_checked : box27919_1_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram107_run (by decide +kernel)

def box27919_1_gram105 : Tree 12 := .split 2 0x97837321 3 7 (132174061518302) box27919_1_gram106 box27919_1_gram107
private theorem box27919_1_gram105_checked : box27919_1_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram105_run box27919_1_gram105_left_eq box27919_1_gram105_right_eq box27919_1_gram106_checked box27919_1_gram107_checked

def box27919_1_gram103 : Tree 12 := .split 15 0x321021303210987597839853975373212130321085412130547182713271 1 7 (-85872992000668) box27919_1_gram104 box27919_1_gram105
private theorem box27919_1_gram103_checked : box27919_1_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram102_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram103_run box27919_1_gram103_left_eq box27919_1_gram103_right_eq box27919_1_gram104_checked box27919_1_gram105_checked

private def box27919_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram102_right.bind (run row27919Orientation.signs 32 0x73207310328771547054708340838263504363826372806276326081547163714371827132712130632032106184608471547653618254718271327140517321532121306320321061756084715480435043658285715471437182713271405150214350213032107154504354714371327121303210715454713271502143502130321071545471327185415021215071545471))).map Grid.toRows)
private def box27919_1_gram108_run0 : Option (Grid 12) := box27919_1_gram108_run0Rows.map Grid.ofRows
private theorem box27919_1_gram108_run0_eq : (box27919_1_gram102_right.bind (run row27919Orientation.signs 32 0x73207310328771547054708340838263504363826372806276326081547163714371827132712130632032106184608471547653618254718271327140517321532121306320321061756084715480435043658285715471437182713271405150214350213032107154504354714371327121303210715454713271502143502130321071545471327185415021215071545471)) = box27919_1_gram108_run0 := by decide +kernel

private def box27919_1_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram108_run0.bind (run row27919Orientation.signs 32 0x732073103287715470547083408382635043638263728062763260815471637143718271327121306320321061846084715476536182547182713271405173215321213063203210617560847154804350436582))).map Grid.toRows)
private def box27919_1_gram108_run32 : Option (Grid 12) := box27919_1_gram108_run32Rows.map Grid.ofRows
private theorem box27919_1_gram108_run32_eq : (box27919_1_gram108_run0.bind (run row27919Orientation.signs 32 0x732073103287715470547083408382635043638263728062763260815471637143718271327121306320321061846084715476536182547182713271405173215321213063203210617560847154804350436582)) = box27919_1_gram108_run32 := by decide +kernel

private def box27919_1_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram108_run32.bind (run row27919Orientation.signs 10 0x7320731032877154705470834083826350436382))).map Grid.toRows)
private def box27919_1_gram108_run64 : Option (Grid 12) := box27919_1_gram108_run64Rows.map Grid.ofRows
private theorem box27919_1_gram108_run64_eq : (box27919_1_gram108_run32.bind (run row27919Orientation.signs 10 0x7320731032877154705470834083826350436382)) = box27919_1_gram108_run64 := by decide +kernel

private theorem box27919_1_gram108_run : box27919_1_gram102_right.bind (run row27919Orientation.signs 74 0x73207310328771547054708340838263504363826372806276326081547163714371827132712130632032106184608471547653618254718271327140517321532121306320321061756084715480435043658285715471437182713271405150214350213032107154504354714371327121303210715454713271502143502130321071545471327185415021215071545471) = box27919_1_gram108_run64 :=
  run_from_eq row27919Orientation.signs 32 42 0x73207310328771547054708340838263504363826372806276326081547163714371827132712130632032106184608471547653618254718271327140517321532121306320321061756084715480435043658285715471437182713271405150214350213032107154504354714371327121303210715454713271502143502130321071545471327185415021215071545471 box27919_1_gram108_run0_eq (run_from_eq row27919Orientation.signs 32 10 0x732073103287715470547083408382635043638263728062763260815471637143718271327121306320321061846084715476536182547182713271405173215321213063203210617560847154804350436582 box27919_1_gram108_run32_eq (box27919_1_gram108_run64_eq))

def box27919_1_gram108 : Tree 12 := .close 74 0x73207310328771547054708340838263504363826372806276326081547163714371827132712130632032106184608471547653618254718271327140517321532121306320321061756084715480435043658285715471437182713271405150214350213032107154504354714371327121303210715454713271502143502130321071545471327185415021215071545471
private theorem box27919_1_gram108_checked : box27919_1_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram102_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram108_run (by decide +kernel)

def box27919_1_gram102 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27919_1_gram103 box27919_1_gram108
theorem box27919_1_gram102_checked : box27919_1_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram102_run box27919_1_gram102_left_eq box27919_1_gram102_right_eq box27919_1_gram103_checked box27919_1_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
