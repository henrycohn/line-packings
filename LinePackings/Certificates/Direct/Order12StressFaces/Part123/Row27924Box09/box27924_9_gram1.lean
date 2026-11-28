module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09.Bounds

/-! # Gram checks for row 27924 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram0_left.bind (run row27924Orientation.signs 9 0x502132102130321021303210213082713271))).map Grid.toRows)
private def box27924_9_gram1_run0 : Option (Grid 12) := box27924_9_gram1_run0Rows.map Grid.ofRows
private theorem box27924_9_gram1_run0_eq : (box27924_9_gram0_left.bind (run row27924Orientation.signs 9 0x502132102130321021303210213082713271)) = box27924_9_gram1_run0 := by decide +kernel

private theorem box27924_9_gram1_run : box27924_9_gram0_left.bind (run row27924Orientation.signs 9 0x502132102130321021303210213082713271) = box27924_9_gram1_run0 :=
  box27924_9_gram1_run0_eq

private def box27924_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram1_run0 0 0 3 7 (82731652138774) false).map Grid.toRows)
private def box27924_9_gram1_left : Option (Grid 12) := box27924_9_gram1_leftRows.map Grid.ofRows
private theorem box27924_9_gram1_left_eq : splitChild? row27924Orientation.signs box27924_9_gram1_run0 0 0 3 7 (82731652138774) false = box27924_9_gram1_left := by decide +kernel

private def box27924_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram1_run0 0 0 3 7 (82731652138774) true).map Grid.toRows)
private def box27924_9_gram1_right : Option (Grid 12) := box27924_9_gram1_rightRows.map Grid.ofRows
private theorem box27924_9_gram1_right_eq : splitChild? row27924Orientation.signs box27924_9_gram1_run0 0 0 3 7 (82731652138774) true = box27924_9_gram1_right := by decide +kernel

private theorem box27924_9_gram2_run : box27924_9_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_9_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_9_gram1_left

private def box27924_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram1_left 0 0 1 7 (-151418288407746) false).map Grid.toRows)
private def box27924_9_gram2_left : Option (Grid 12) := box27924_9_gram2_leftRows.map Grid.ofRows
private theorem box27924_9_gram2_left_eq : splitChild? row27924Orientation.signs box27924_9_gram1_left 0 0 1 7 (-151418288407746) false = box27924_9_gram2_left := by decide +kernel

private def box27924_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram1_left 0 0 1 7 (-151418288407746) true).map Grid.toRows)
private def box27924_9_gram2_right : Option (Grid 12) := box27924_9_gram2_rightRows.map Grid.ofRows
private theorem box27924_9_gram2_right_eq : splitChild? row27924Orientation.signs box27924_9_gram1_left 0 0 1 7 (-151418288407746) true = box27924_9_gram2_right := by decide +kernel

private def box27924_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_9_gram3_run0 : Option (Grid 12) := box27924_9_gram3_run0Rows.map Grid.ofRows
private theorem box27924_9_gram3_run0_eq : (box27924_9_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_9_gram3_run0 := by decide +kernel

private theorem box27924_9_gram3_run : box27924_9_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_9_gram3_run0 :=
  box27924_9_gram3_run0_eq

def box27924_9_gram3 : Tree 12 := .close 3 0x321021733271
private theorem box27924_9_gram3_checked : box27924_9_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram3_run (by decide +kernel)

private def box27924_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_9_gram4_run0 : Option (Grid 12) := box27924_9_gram4_run0Rows.map Grid.ofRows
private theorem box27924_9_gram4_run0_eq : (box27924_9_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_9_gram4_run0 := by decide +kernel

private theorem box27924_9_gram4_run : box27924_9_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_9_gram4_run0 :=
  box27924_9_gram4_run0_eq

private def box27924_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram4_run0 0 0 3 7 (53024529500344) false).map Grid.toRows)
private def box27924_9_gram4_left : Option (Grid 12) := box27924_9_gram4_leftRows.map Grid.ofRows
private theorem box27924_9_gram4_left_eq : splitChild? row27924Orientation.signs box27924_9_gram4_run0 0 0 3 7 (53024529500344) false = box27924_9_gram4_left := by decide +kernel

private def box27924_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram4_run0 0 0 3 7 (53024529500344) true).map Grid.toRows)
private def box27924_9_gram4_right : Option (Grid 12) := box27924_9_gram4_rightRows.map Grid.ofRows
private theorem box27924_9_gram4_right_eq : splitChild? row27924Orientation.signs box27924_9_gram4_run0 0 0 3 7 (53024529500344) true = box27924_9_gram4_right := by decide +kernel

private def box27924_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram4_left.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_9_gram5_run0 : Option (Grid 12) := box27924_9_gram5_run0Rows.map Grid.ofRows
private theorem box27924_9_gram5_run0_eq : (box27924_9_gram4_left.bind (run row27924Orientation.signs 1 0x9783)) = box27924_9_gram5_run0 := by decide +kernel

private theorem box27924_9_gram5_run : box27924_9_gram4_left.bind (run row27924Orientation.signs 1 0x9783) = box27924_9_gram5_run0 :=
  box27924_9_gram5_run0_eq

private def box27924_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram5_run0 0 0 1 7 (-132361008583565) false).map Grid.toRows)
private def box27924_9_gram5_left : Option (Grid 12) := box27924_9_gram5_leftRows.map Grid.ofRows
private theorem box27924_9_gram5_left_eq : splitChild? row27924Orientation.signs box27924_9_gram5_run0 0 0 1 7 (-132361008583565) false = box27924_9_gram5_left := by decide +kernel

private def box27924_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram5_run0 0 0 1 7 (-132361008583565) true).map Grid.toRows)
private def box27924_9_gram5_right : Option (Grid 12) := box27924_9_gram5_rightRows.map Grid.ofRows
private theorem box27924_9_gram5_right_eq : splitChild? row27924Orientation.signs box27924_9_gram5_run0 0 0 1 7 (-132361008583565) true = box27924_9_gram5_right := by decide +kernel

private def box27924_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram5_left.bind (run row27924Orientation.signs 32 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273b753b25360525041403185215321213043103210527340315321435021303210527350734051a541854153215021917021303210217354714371827132717031))).map Grid.toRows)
private def box27924_9_gram6_run0 : Option (Grid 12) := box27924_9_gram6_run0Rows.map Grid.ofRows
private theorem box27924_9_gram6_run0_eq : (box27924_9_gram5_left.bind (run row27924Orientation.signs 32 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273b753b25360525041403185215321213043103210527340315321435021303210527350734051a541854153215021917021303210217354714371827132717031)) = box27924_9_gram6_run0 := by decide +kernel

private def box27924_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram6_run0.bind (run row27924Orientation.signs 29 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273))).map Grid.toRows)
private def box27924_9_gram6_run32 : Option (Grid 12) := box27924_9_gram6_run32Rows.map Grid.ofRows
private theorem box27924_9_gram6_run32_eq : (box27924_9_gram6_run0.bind (run row27924Orientation.signs 29 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273)) = box27924_9_gram6_run32 := by decide +kernel

private theorem box27924_9_gram6_run : box27924_9_gram5_left.bind (run row27924Orientation.signs 61 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273b753b25360525041403185215321213043103210527340315321435021303210527350734051a541854153215021917021303210217354714371827132717031) = box27924_9_gram6_run32 :=
  run_from_eq row27924Orientation.signs 32 29 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273b753b25360525041403185215321213043103210527340315321435021303210527350734051a541854153215021917021303210217354714371827132717031 box27924_9_gram6_run0_eq (box27924_9_gram6_run32_eq)

def box27924_9_gram6 : Tree 12 := .close 61 0xa174a793a392a192a352913292a1a265a58465b3a562a162635261529132a28165b39283635265b3527365b263525321213063203210b2735273b753b25360525041403185215321213043103210527340315321435021303210527350734051a541854153215021917021303210217354714371827132717031
private theorem box27924_9_gram6_checked : box27924_9_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram6_run (by decide +kernel)

private def box27924_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471))).map Grid.toRows)
private def box27924_9_gram7_run0 : Option (Grid 12) := box27924_9_gram7_run0Rows.map Grid.ofRows
private theorem box27924_9_gram7_run0_eq : (box27924_9_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471)) = box27924_9_gram7_run0 := by decide +kernel

private theorem box27924_9_gram7_run : box27924_9_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471) = box27924_9_gram7_run0 :=
  box27924_9_gram7_run0_eq

private def box27924_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram7_run0 0 0 3 7 (38170968181129) false).map Grid.toRows)
private def box27924_9_gram7_left : Option (Grid 12) := box27924_9_gram7_leftRows.map Grid.ofRows
private theorem box27924_9_gram7_left_eq : splitChild? row27924Orientation.signs box27924_9_gram7_run0 0 0 3 7 (38170968181129) false = box27924_9_gram7_left := by decide +kernel

private def box27924_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram7_run0 0 0 3 7 (38170968181129) true).map Grid.toRows)
private def box27924_9_gram7_right : Option (Grid 12) := box27924_9_gram7_rightRows.map Grid.ofRows
private theorem box27924_9_gram7_right_eq : splitChild? row27924Orientation.signs box27924_9_gram7_run0 0 0 3 7 (38170968181129) true = box27924_9_gram7_right := by decide +kernel

private def box27924_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram7_left.bind (run row27924Orientation.signs 14 0x5341b397b4754375b873b753b397b753915353419287978395734371))).map Grid.toRows)
private def box27924_9_gram8_run0 : Option (Grid 12) := box27924_9_gram8_run0Rows.map Grid.ofRows
private theorem box27924_9_gram8_run0_eq : (box27924_9_gram7_left.bind (run row27924Orientation.signs 14 0x5341b397b4754375b873b753b397b753915353419287978395734371)) = box27924_9_gram8_run0 := by decide +kernel

private theorem box27924_9_gram8_run : box27924_9_gram7_left.bind (run row27924Orientation.signs 14 0x5341b397b4754375b873b753b397b753915353419287978395734371) = box27924_9_gram8_run0 :=
  box27924_9_gram8_run0_eq

private def box27924_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram8_run0 0 0 1 7 (-122832368671474) false).map Grid.toRows)
private def box27924_9_gram8_left : Option (Grid 12) := box27924_9_gram8_leftRows.map Grid.ofRows
private theorem box27924_9_gram8_left_eq : splitChild? row27924Orientation.signs box27924_9_gram8_run0 0 0 1 7 (-122832368671474) false = box27924_9_gram8_left := by decide +kernel

private def box27924_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_9_gram8_run0 0 0 1 7 (-122832368671474) true).map Grid.toRows)
private def box27924_9_gram8_right : Option (Grid 12) := box27924_9_gram8_rightRows.map Grid.ofRows
private theorem box27924_9_gram8_right_eq : splitChild? row27924Orientation.signs box27924_9_gram8_run0 0 0 1 7 (-122832368671474) true = box27924_9_gram8_right := by decide +kernel

private def box27924_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram8_left.bind (run row27924Orientation.signs 32 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43a352b451534121303210a5b9b397a2b64375b1759573b2735273b753b453ba43ba81534121303210b175a3849083917321738073b45354714371827132717031))).map Grid.toRows)
private def box27924_9_gram9_run0 : Option (Grid 12) := box27924_9_gram9_run0Rows.map Grid.ofRows
private theorem box27924_9_gram9_run0_eq : (box27924_9_gram8_left.bind (run row27924Orientation.signs 32 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43a352b451534121303210a5b9b397a2b64375b1759573b2735273b753b453ba43ba81534121303210b175a3849083917321738073b45354714371827132717031)) = box27924_9_gram9_run0 := by decide +kernel

private def box27924_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram9_run0.bind (run row27924Orientation.signs 32 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43))).map Grid.toRows)
private def box27924_9_gram9_run32 : Option (Grid 12) := box27924_9_gram9_run32Rows.map Grid.ofRows
private theorem box27924_9_gram9_run32_eq : (box27924_9_gram9_run0.bind (run row27924Orientation.signs 32 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43)) = box27924_9_gram9_run32 := by decide +kernel

private theorem box27924_9_gram9_run : box27924_9_gram8_left.bind (run row27924Orientation.signs 64 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43a352b451534121303210a5b9b397a2b64375b1759573b2735273b753b453ba43ba81534121303210b175a3849083917321738073b45354714371827132717031) = box27924_9_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43a352b451534121303210a5b9b397a2b64375b1759573b2735273b753b453ba43ba81534121303210b175a3849083917321738073b45354714371827132717031 box27924_9_gram9_run0_eq (box27924_9_gram9_run32_eq)

def box27924_9_gram9 : Tree 12 := .close 64 0x92a192302130321021a832b7a2b6b2a6ba84a174a793b873b273b753b453ba43a192a35292a1a281b45121303210a5b9b397a2b6b175b27392735273b753ba43a352b451534121303210a5b9b397a2b64375b1759573b2735273b753b453ba43ba81534121303210b175a3849083917321738073b45354714371827132717031
private theorem box27924_9_gram9_checked : box27924_9_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_9_gram9_run (by decide +kernel)

private def box27924_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram8_right.bind (run row27924Orientation.signs 32 0xa074a793a3927092a372a072a752a53292a1a28121303210a7b921a8a2b6ba84a584b873b27392735273b753b453ba43534140313270b475a3849173547143717031))).map Grid.toRows)
private def box27924_9_gram10_run0 : Option (Grid 12) := box27924_9_gram10_run0Rows.map Grid.ofRows
private theorem box27924_9_gram10_run0_eq : (box27924_9_gram8_right.bind (run row27924Orientation.signs 32 0xa074a793a3927092a372a072a752a53292a1a28121303210a7b921a8a2b6ba84a584b873b27392735273b753b453ba43534140313270b475a3849173547143717031)) = box27924_9_gram10_run0 := by decide +kernel

private def box27924_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram10_run0.bind (run row27924Orientation.signs 1 0xa074))).map Grid.toRows)
private def box27924_9_gram10_run32 : Option (Grid 12) := box27924_9_gram10_run32Rows.map Grid.ofRows
private theorem box27924_9_gram10_run32_eq : (box27924_9_gram10_run0.bind (run row27924Orientation.signs 1 0xa074)) = box27924_9_gram10_run32 := by decide +kernel

private theorem box27924_9_gram10_run : box27924_9_gram8_right.bind (run row27924Orientation.signs 33 0xa074a793a3927092a372a072a752a53292a1a28121303210a7b921a8a2b6ba84a584b873b27392735273b753b453ba43534140313270b475a3849173547143717031) = box27924_9_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0xa074a793a3927092a372a072a752a53292a1a28121303210a7b921a8a2b6ba84a584b873b27392735273b753b453ba43534140313270b475a3849173547143717031 box27924_9_gram10_run0_eq (box27924_9_gram10_run32_eq)

def box27924_9_gram10 : Tree 12 := .close 33 0xa074a793a3927092a372a072a752a53292a1a28121303210a7b921a8a2b6ba84a584b873b27392735273b753b453ba43534140313270b475a3849173547143717031
private theorem box27924_9_gram10_checked : box27924_9_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram10_run (by decide +kernel)

def box27924_9_gram8 : Tree 12 := .split 14 0x5341b397b4754375b873b753b397b753915353419287978395734371 1 7 (-122832368671474) box27924_9_gram9 box27924_9_gram10
private theorem box27924_9_gram8_checked : box27924_9_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram8_run box27924_9_gram8_left_eq box27924_9_gram8_right_eq box27924_9_gram9_checked box27924_9_gram10_checked

private def box27924_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram7_right.bind (run row27924Orientation.signs 32 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b382735273b0738073b753705365b263522130632032108597b3979573b27352739073b753b25360524031502121303210b3979783527321735073b753437132717031))).map Grid.toRows)
private def box27924_9_gram11_run0 : Option (Grid 12) := box27924_9_gram11_run0Rows.map Grid.ofRows
private theorem box27924_9_gram11_run0_eq : (box27924_9_gram7_right.bind (run row27924Orientation.signs 32 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b382735273b0738073b753705365b263522130632032108597b3979573b27352739073b753b25360524031502121303210b3979783527321735073b753437132717031)) = box27924_9_gram11_run0 := by decide +kernel

private def box27924_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram11_run0.bind (run row27924Orientation.signs 31 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b38273))).map Grid.toRows)
private def box27924_9_gram11_run32 : Option (Grid 12) := box27924_9_gram11_run32Rows.map Grid.ofRows
private theorem box27924_9_gram11_run32_eq : (box27924_9_gram11_run0.bind (run row27924Orientation.signs 31 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b38273)) = box27924_9_gram11_run32 := by decide +kernel

private theorem box27924_9_gram11_run : box27924_9_gram7_right.bind (run row27924Orientation.signs 63 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b382735273b0738073b753705365b263522130632032108597b3979573b27352739073b753b25360524031502121303210b3979783527321735073b753437132717031) = box27924_9_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 31 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b382735273b0738073b753705365b263522130632032108597b3979573b27352739073b753b25360524031502121303210b3979783527321735073b753437132717031 box27924_9_gram11_run0_eq (box27924_9_gram11_run32_eq)

def box27924_9_gram11 : Tree 12 := .close 63 0x21a882a5a265a584a574a17465b3a79382735273a562a352635221303210b397a2b665b3b2735273b753a5626352a281ba9021303210b397a08465b382735273b0738073b753705365b263522130632032108597b3979573b27352739073b753b25360524031502121303210b3979783527321735073b753437132717031
private theorem box27924_9_gram11_checked : box27924_9_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram11_run (by decide +kernel)

def box27924_9_gram7 : Tree 12 := .split 8 0x5341a04140314371a541854143505471 3 7 (38170968181129) box27924_9_gram8 box27924_9_gram11
private theorem box27924_9_gram7_checked : box27924_9_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram7_run box27924_9_gram7_left_eq box27924_9_gram7_right_eq box27924_9_gram8_checked box27924_9_gram11_checked

def box27924_9_gram5 : Tree 12 := .split 1 0x9783 1 7 (-132361008583565) box27924_9_gram6 box27924_9_gram7
private theorem box27924_9_gram5_checked : box27924_9_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram5_run box27924_9_gram5_left_eq box27924_9_gram5_right_eq box27924_9_gram6_checked box27924_9_gram7_checked

private def box27924_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram4_right.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b7538132713254714371b05170314031852173215321435021303210528782735073713285215321a0215021213032108273a28121303210b17597832173b753437132717031))).map Grid.toRows)
private def box27924_9_gram12_run0 : Option (Grid 12) := box27924_9_gram12_run0Rows.map Grid.ofRows
private theorem box27924_9_gram12_run0_eq : (box27924_9_gram4_right.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b7538132713254714371b05170314031852173215321435021303210528782735073713285215321a0215021213032108273a28121303210b17597832173b753437132717031)) = box27924_9_gram12_run0 := by decide +kernel

private def box27924_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram12_run0.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b75381327132))).map Grid.toRows)
private def box27924_9_gram12_run32 : Option (Grid 12) := box27924_9_gram12_run32Rows.map Grid.ofRows
private theorem box27924_9_gram12_run32_eq : (box27924_9_gram12_run0.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b75381327132)) = box27924_9_gram12_run32 := by decide +kernel

private def box27924_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram12_run32.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a062))).map Grid.toRows)
private def box27924_9_gram12_run64 : Option (Grid 12) := box27924_9_gram12_run64Rows.map Grid.ofRows
private theorem box27924_9_gram12_run64_eq : (box27924_9_gram12_run32.bind (run row27924Orientation.signs 32 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a062)) = box27924_9_gram12_run64 := by decide +kernel

private def box27924_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram12_run64.bind (run row27924Orientation.signs 5 0xb162b1526152b2a161a8))).map Grid.toRows)
private def box27924_9_gram12_run96 : Option (Grid 12) := box27924_9_gram12_run96Rows.map Grid.ofRows
private theorem box27924_9_gram12_run96_eq : (box27924_9_gram12_run64.bind (run row27924Orientation.signs 5 0xb162b1526152b2a161a8)) = box27924_9_gram12_run96 := by decide +kernel

private theorem box27924_9_gram12_run : box27924_9_gram4_right.bind (run row27924Orientation.signs 101 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b7538132713254714371b05170314031852173215321435021303210528782735073713285215321a0215021213032108273a28121303210b17597832173b753437132717031) = box27924_9_gram12_run96 :=
  run_from_eq row27924Orientation.signs 32 69 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b7538132713254714371b05170314031852173215321435021303210528782735073713285215321a0215021213032108273a28121303210b17597832173b753437132717031 box27924_9_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 37 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b75381327132 box27924_9_gram12_run32_eq (run_from_eq row27924Orientation.signs 32 5 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a062 box27924_9_gram12_run64_eq (box27924_9_gram12_run96_eq)))

def box27924_9_gram12 : Tree 12 := .close 101 0xb162b1526152b2a161a85287a2b6b2a6a17465b38573b25365b2a1b2ba62a2818541ba2186215321a7906320612032105287a2b6b2a6a184a08497838573827390738073b2538672a06276526352b15261526052813270325032a281547185417031403173215321ba904350213032105287a184a084978385738273b073907380735073b7538132713254714371b05170314031852173215321435021303210528782735073713285215321a0215021213032108273a28121303210b17597832173b753437132717031
private theorem box27924_9_gram12_checked : box27924_9_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram12_run (by decide +kernel)

def box27924_9_gram4 : Tree 12 := .split 2 0x85415471 3 7 (53024529500344) box27924_9_gram5 box27924_9_gram12
private theorem box27924_9_gram4_checked : box27924_9_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_9_gram4_run box27924_9_gram4_left_eq box27924_9_gram4_right_eq box27924_9_gram5_checked box27924_9_gram12_checked

def box27924_9_gram2 : Tree 12 := .split 0 0x0 1 7 (-151418288407746) box27924_9_gram3 box27924_9_gram4
private theorem box27924_9_gram2_checked : box27924_9_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram2_run box27924_9_gram2_left_eq box27924_9_gram2_right_eq box27924_9_gram3_checked box27924_9_gram4_checked

private def box27924_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_9_gram1_right.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_9_gram13_run0 : Option (Grid 12) := box27924_9_gram13_run0Rows.map Grid.ofRows
private theorem box27924_9_gram13_run0_eq : (box27924_9_gram1_right.bind (run row27924Orientation.signs 1 0x3271)) = box27924_9_gram13_run0 := by decide +kernel

private theorem box27924_9_gram13_run : box27924_9_gram1_right.bind (run row27924Orientation.signs 1 0x3271) = box27924_9_gram13_run0 :=
  box27924_9_gram13_run0_eq

def box27924_9_gram13 : Tree 12 := .close 1 0x3271
private theorem box27924_9_gram13_checked : box27924_9_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_9_gram13_run (by decide +kernel)

def box27924_9_gram1 : Tree 12 := .split 9 0x502132102130321021303210213082713271 3 7 (82731652138774) box27924_9_gram2 box27924_9_gram13
theorem box27924_9_gram1_checked : box27924_9_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_9_gram1_run box27924_9_gram1_left_eq box27924_9_gram1_right_eq box27924_9_gram2_checked box27924_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
