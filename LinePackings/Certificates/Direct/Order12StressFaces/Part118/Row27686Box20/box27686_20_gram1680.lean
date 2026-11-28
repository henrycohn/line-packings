module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1640_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_20_gram1680_run0 : Option (Grid 12) := box27686_20_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1680_run0_eq : (box27686_20_gram1640_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_20_gram1680_run0 := by decide +kernel

private theorem box27686_20_gram1680_run : box27686_20_gram1640_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_20_gram1680_run0 :=
  box27686_20_gram1680_run0_eq

private def box27686_20_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1680_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1680_left : Option (Grid 12) := box27686_20_gram1680_leftRows.map Grid.ofRows
private theorem box27686_20_gram1680_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1680_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1680_left := by decide +kernel

private def box27686_20_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1680_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1680_right : Option (Grid 12) := box27686_20_gram1680_rightRows.map Grid.ofRows
private theorem box27686_20_gram1680_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1680_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1680_right := by decide +kernel

private def box27686_20_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1680_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram1681_run0 : Option (Grid 12) := box27686_20_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1681_run0_eq : (box27686_20_gram1680_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1681_run0 := by decide +kernel

private theorem box27686_20_gram1681_run : box27686_20_gram1680_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1681_run0 :=
  box27686_20_gram1681_run0_eq

private def box27686_20_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1681_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1681_left : Option (Grid 12) := box27686_20_gram1681_leftRows.map Grid.ofRows
private theorem box27686_20_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1681_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1681_left := by decide +kernel

private def box27686_20_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1681_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1681_right : Option (Grid 12) := box27686_20_gram1681_rightRows.map Grid.ofRows
private theorem box27686_20_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1681_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1681_right := by decide +kernel

private def box27686_20_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1681_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1682_run0 : Option (Grid 12) := box27686_20_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1682_run0_eq : (box27686_20_gram1681_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1682_run0 := by decide +kernel

private theorem box27686_20_gram1682_run : box27686_20_gram1681_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1682_run0 :=
  box27686_20_gram1682_run0_eq

private def box27686_20_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1682_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1682_left : Option (Grid 12) := box27686_20_gram1682_leftRows.map Grid.ofRows
private theorem box27686_20_gram1682_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1682_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1682_left := by decide +kernel

private def box27686_20_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1682_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1682_right : Option (Grid 12) := box27686_20_gram1682_rightRows.map Grid.ofRows
private theorem box27686_20_gram1682_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1682_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1682_right := by decide +kernel

private def box27686_20_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1682_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1683_run0 : Option (Grid 12) := box27686_20_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1683_run0_eq : (box27686_20_gram1682_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031)) = box27686_20_gram1683_run0 := by decide +kernel

private theorem box27686_20_gram1683_run : box27686_20_gram1682_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031) = box27686_20_gram1683_run0 :=
  box27686_20_gram1683_run0_eq

private def box27686_20_gram1683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1683_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1683_left : Option (Grid 12) := box27686_20_gram1683_leftRows.map Grid.ofRows
private theorem box27686_20_gram1683_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1683_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1683_left := by decide +kernel

private def box27686_20_gram1683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1683_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1683_right : Option (Grid 12) := box27686_20_gram1683_rightRows.map Grid.ofRows
private theorem box27686_20_gram1683_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1683_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1683_right := by decide +kernel

private def box27686_20_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1683_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1684_run0 : Option (Grid 12) := box27686_20_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1684_run0_eq : (box27686_20_gram1683_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371)) = box27686_20_gram1684_run0 := by decide +kernel

private theorem box27686_20_gram1684_run : box27686_20_gram1683_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371) = box27686_20_gram1684_run0 :=
  box27686_20_gram1684_run0_eq

private def box27686_20_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1684_run0 0 0 3 7 (94807086472966) false).map Grid.toRows)
private def box27686_20_gram1684_left : Option (Grid 12) := box27686_20_gram1684_leftRows.map Grid.ofRows
private theorem box27686_20_gram1684_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1684_run0 0 0 3 7 (94807086472966) false = box27686_20_gram1684_left := by decide +kernel

private def box27686_20_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1684_run0 0 0 3 7 (94807086472966) true).map Grid.toRows)
private def box27686_20_gram1684_right : Option (Grid 12) := box27686_20_gram1684_rightRows.map Grid.ofRows
private theorem box27686_20_gram1684_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1684_run0 0 0 3 7 (94807086472966) true = box27686_20_gram1684_right := by decide +kernel

private def box27686_20_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1684_left.bind (run row27686Orientation.signs 32 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653635287a19541854184a0213021a7849381939783a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1685_run0 : Option (Grid 12) := box27686_20_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1685_run0_eq : (box27686_20_gram1684_left.bind (run row27686Orientation.signs 32 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653635287a19541854184a0213021a7849381939783a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270)) = box27686_20_gram1685_run0 := by decide +kernel

private def box27686_20_gram1685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1685_run0.bind (run row27686Orientation.signs 21 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653))).map Grid.toRows)
private def box27686_20_gram1685_run32 : Option (Grid 12) := box27686_20_gram1685_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1685_run32_eq : (box27686_20_gram1685_run0.bind (run row27686Orientation.signs 21 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653)) = box27686_20_gram1685_run32 := by decide +kernel

private theorem box27686_20_gram1685_run : box27686_20_gram1684_left.bind (run row27686Orientation.signs 53 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653635287a19541854184a0213021a7849381939783a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270) = box27686_20_gram1685_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653635287a19541854184a0213021a7849381939783a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270 box27686_20_gram1685_run0_eq (box27686_20_gram1685_run32_eq)

def box27686_20_gram1685 : Tree 12 := .close 53 0x10a3a07370a2a382a082826186b996b8967586756175957186217621984061a5857382739753a6537653635287a19541854184a0213021a7849381939783a2735273807391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270
private theorem box27686_20_gram1685_checked : box27686_20_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1684_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1685_run (by decide +kernel)

private def box27686_20_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1684_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a09740213021a7849381938573a27382735273807391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1686_run0 : Option (Grid 12) := box27686_20_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1686_run0_eq : (box27686_20_gram1684_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a09740213021a7849381938573a27382735273807391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031)) = box27686_20_gram1686_run0 := by decide +kernel

private def box27686_20_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1686_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b8967586756175957186217621984061a59753a6537653))).map Grid.toRows)
private def box27686_20_gram1686_run32 : Option (Grid 12) := box27686_20_gram1686_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1686_run32_eq : (box27686_20_gram1686_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b8967586756175957186217621984061a59753a6537653)) = box27686_20_gram1686_run32 := by decide +kernel

private theorem box27686_20_gram1686_run : box27686_20_gram1684_right.bind (run row27686Orientation.signs 48 0x70627681608186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a09740213021a7849381938573a27382735273807391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031) = box27686_20_gram1686_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x70627681608186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a09740213021a7849381938573a27382735273807391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031 box27686_20_gram1686_run0_eq (box27686_20_gram1686_run32_eq)

def box27686_20_gram1686 : Tree 12 := .close 48 0x70627681608186b996b8967586756175957186217621984061a59753a6537653635252a19541854184a09740213021a7849381938573a27382735273807391436372403198a03270a94043a732a787a3a073807376536372a072a37153717031
private theorem box27686_20_gram1686_checked : box27686_20_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1684_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1686_run (by decide +kernel)

def box27686_20_gram1684 : Tree 12 := .split 5 0x547187a375a1a471a371 3 7 (94807086472966) box27686_20_gram1685 box27686_20_gram1686
private theorem box27686_20_gram1684_checked : box27686_20_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1683_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1684_run box27686_20_gram1684_left_eq box27686_20_gram1684_right_eq box27686_20_gram1685_checked box27686_20_gram1686_checked

private def box27686_20_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1683_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a587a380a3a3729571a271a05195415031a6212130321021a78273507397536152857154715371a27152719541213082a732a721a7a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1687_run0 : Option (Grid 12) := box27686_20_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1687_run0_eq : (box27686_20_gram1683_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a587a380a3a3729571a271a05195415031a6212130321021a78273507397536152857154715371a27152719541213082a732a721a7a27387a175a154a1a471a371)) = box27686_20_gram1687_run0 := by decide +kernel

private def box27686_20_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1687_run0.bind (run row27686Orientation.signs 26 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a5))).map Grid.toRows)
private def box27686_20_gram1687_run32 : Option (Grid 12) := box27686_20_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1687_run32_eq : (box27686_20_gram1687_run0.bind (run row27686Orientation.signs 26 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a5)) = box27686_20_gram1687_run32 := by decide +kernel

private theorem box27686_20_gram1687_run : box27686_20_gram1683_right.bind (run row27686Orientation.signs 58 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a587a380a3a3729571a271a05195415031a6212130321021a78273507397536152857154715371a27152719541213082a732a721a7a27387a175a154a1a471a371) = box27686_20_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a587a380a3a3729571a271a05195415031a6212130321021a78273507397536152857154715371a27152719541213082a732a721a7a27387a175a154a1a471a371 box27686_20_gram1687_run0_eq (box27686_20_gram1687_run32_eq)

def box27686_20_gram1687 : Tree 12 := .close 58 0x86212130321086b996b832a721a798b696758675617587a385a382a38573a273a37286217621a32198a0a9402130321021a761a587a380a3a3729571a271a05195415031a6212130321021a78273507397536152857154715371a27152719541213082a732a721a7a27387a175a154a1a471a371
private theorem box27686_20_gram1687_checked : box27686_20_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1683_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1687_run (by decide +kernel)

def box27686_20_gram1683 : Tree 12 := .split 8 0x4031327032a79143a072a37143717031 1 10 (127490167093844) box27686_20_gram1684 box27686_20_gram1687
private theorem box27686_20_gram1683_checked : box27686_20_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1682_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1683_run box27686_20_gram1683_left_eq box27686_20_gram1683_right_eq box27686_20_gram1684_checked box27686_20_gram1687_checked

private def box27686_20_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1682_right.bind (run row27686Orientation.signs 32 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130321021a7a073a271213021a7a273327032a79143a07260725471a371437176517031))).map Grid.toRows)
private def box27686_20_gram1688_run0 : Option (Grid 12) := box27686_20_gram1688_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1688_run0_eq : (box27686_20_gram1682_right.bind (run row27686Orientation.signs 32 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130321021a7a073a271213021a7a273327032a79143a07260725471a371437176517031)) = box27686_20_gram1688_run0 := by decide +kernel

private def box27686_20_gram1688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1688_run0.bind (run row27686Orientation.signs 32 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37221303210))).map Grid.toRows)
private def box27686_20_gram1688_run32 : Option (Grid 12) := box27686_20_gram1688_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1688_run32_eq : (box27686_20_gram1688_run0.bind (run row27686Orientation.signs 32 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37221303210)) = box27686_20_gram1688_run32 := by decide +kernel

private theorem box27686_20_gram1688_run : box27686_20_gram1682_right.bind (run row27686Orientation.signs 64 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130321021a7a073a271213021a7a273327032a79143a07260725471a371437176517031) = box27686_20_gram1688_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130321021a7a073a271213021a7a273327032a79143a07260725471a371437176517031 box27686_20_gram1688_run0_eq (box27686_20_gram1688_run32_eq)

private def box27686_20_gram1688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1688_run32 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1688_left : Option (Grid 12) := box27686_20_gram1688_leftRows.map Grid.ofRows
private theorem box27686_20_gram1688_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1688_run32 0 0 1 10 (127490167093844) false = box27686_20_gram1688_left := by decide +kernel

private def box27686_20_gram1688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1688_run32 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1688_right : Option (Grid 12) := box27686_20_gram1688_rightRows.map Grid.ofRows
private theorem box27686_20_gram1688_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1688_run32 0 0 1 10 (127490167093844) true = box27686_20_gram1688_right := by decide +kernel

private def box27686_20_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1688_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371762198a0a94097402130321021a7617587a38173a07380739753a37287a15371a27140519541762121306320321021a761a587a35073a37275a154a150a1a471a271a62121303210))).map Grid.toRows)
private def box27686_20_gram1689_run0 : Option (Grid 12) := box27686_20_gram1689_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1689_run0_eq : (box27686_20_gram1688_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371762198a0a94097402130321021a7617587a38173a07380739753a37287a15371a27140519541762121306320321021a761a587a35073a37275a154a150a1a471a271a62121303210)) = box27686_20_gram1689_run0 := by decide +kernel

private def box27686_20_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1689_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967586716371762198a0a9409740))).map Grid.toRows)
private def box27686_20_gram1689_run32 : Option (Grid 12) := box27686_20_gram1689_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1689_run32_eq : (box27686_20_gram1689_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967586716371762198a0a9409740)) = box27686_20_gram1689_run32 := by decide +kernel

private theorem box27686_20_gram1689_run : box27686_20_gram1688_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967586716371762198a0a94097402130321021a7617587a38173a07380739753a37287a15371a27140519541762121306320321021a761a587a35073a37275a154a150a1a471a271a62121303210) = box27686_20_gram1689_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967586716371762198a0a94097402130321021a7617587a38173a07380739753a37287a15371a27140519541762121306320321021a761a587a35073a37275a154a150a1a471a271a62121303210 box27686_20_gram1689_run0_eq (box27686_20_gram1689_run32_eq)

def box27686_20_gram1689 : Tree 12 := .close 43 0x63b996b8b39898b6967586716371762198a0a94097402130321021a7617587a38173a07380739753a37287a15371a27140519541762121306320321021a761a587a35073a37275a154a150a1a471a271a62121303210
private theorem box27686_20_gram1689_checked : box27686_20_gram1689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1688_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1689_run (by decide +kernel)

private def box27686_20_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1688_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_20_gram1690_run0 : Option (Grid 12) := box27686_20_gram1690_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1690_run0_eq : (box27686_20_gram1688_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_20_gram1690_run0 := by decide +kernel

private theorem box27686_20_gram1690_run : box27686_20_gram1688_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_20_gram1690_run0 :=
  box27686_20_gram1690_run0_eq

def box27686_20_gram1690 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_20_gram1690_checked : box27686_20_gram1690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1688_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1690_run (by decide +kernel)

def box27686_20_gram1688 : Tree 12 := .split 64 0x21a761a5a273a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37232a02130321021a7a073a271213021a7a273327032a79143a07260725471a371437176517031 1 10 (127490167093844) box27686_20_gram1689 box27686_20_gram1690
private theorem box27686_20_gram1688_checked : box27686_20_gram1688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1682_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1688_run box27686_20_gram1688_left_eq box27686_20_gram1688_right_eq box27686_20_gram1689_checked box27686_20_gram1690_checked

def box27686_20_gram1682 : Tree 12 := .split 2 0x43a7a371 1 7 (-35859546445317) box27686_20_gram1683 box27686_20_gram1688
private theorem box27686_20_gram1682_checked : box27686_20_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1681_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1682_run box27686_20_gram1682_left_eq box27686_20_gram1682_right_eq box27686_20_gram1683_checked box27686_20_gram1688_checked

private def box27686_20_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1681_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_20_gram1691_run0 : Option (Grid 12) := box27686_20_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1691_run0_eq : (box27686_20_gram1681_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_20_gram1691_run0 := by decide +kernel

private theorem box27686_20_gram1691_run : box27686_20_gram1681_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_20_gram1691_run0 :=
  box27686_20_gram1691_run0_eq

private def box27686_20_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1691_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1691_left : Option (Grid 12) := box27686_20_gram1691_leftRows.map Grid.ofRows
private theorem box27686_20_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1691_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1691_left := by decide +kernel

private def box27686_20_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1691_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1691_right : Option (Grid 12) := box27686_20_gram1691_rightRows.map Grid.ofRows
private theorem box27686_20_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1691_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1691_right := by decide +kernel

private def box27686_20_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1691_left.bind (run row27686Orientation.signs 10 0x21304371327043a732a75073a07275a1a3717031))).map Grid.toRows)
private def box27686_20_gram1692_run0 : Option (Grid 12) := box27686_20_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1692_run0_eq : (box27686_20_gram1691_left.bind (run row27686Orientation.signs 10 0x21304371327043a732a75073a07275a1a3717031)) = box27686_20_gram1692_run0 := by decide +kernel

private theorem box27686_20_gram1692_run : box27686_20_gram1691_left.bind (run row27686Orientation.signs 10 0x21304371327043a732a75073a07275a1a3717031) = box27686_20_gram1692_run0 :=
  box27686_20_gram1692_run0_eq

private def box27686_20_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1692_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1692_left : Option (Grid 12) := box27686_20_gram1692_leftRows.map Grid.ofRows
private theorem box27686_20_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1692_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1692_left := by decide +kernel

private def box27686_20_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1692_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1692_right : Option (Grid 12) := box27686_20_gram1692_rightRows.map Grid.ofRows
private theorem box27686_20_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1692_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1692_right := by decide +kernel

private def box27686_20_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1692_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a62184a02130321021a784939753615252a1a271a0519541503198a0a94097402130321021a752738073914354715371a271403121a787a3a07375a1a471a371a271))).map Grid.toRows)
private def box27686_20_gram1693_run0 : Option (Grid 12) := box27686_20_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1693_run0_eq : (box27686_20_gram1692_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a62184a02130321021a784939753615252a1a271a0519541503198a0a94097402130321021a752738073914354715371a271403121a787a3a07375a1a471a371a271)) = box27686_20_gram1693_run0 := by decide +kernel

private def box27686_20_gram1693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1693_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a621))).map Grid.toRows)
private def box27686_20_gram1693_run32 : Option (Grid 12) := box27686_20_gram1693_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1693_run32_eq : (box27686_20_gram1693_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a621)) = box27686_20_gram1693_run32 := by decide +kernel

private theorem box27686_20_gram1693_run : box27686_20_gram1692_left.bind (run row27686Orientation.signs 61 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a62184a02130321021a784939753615252a1a271a0519541503198a0a94097402130321021a752738073914354715371a271403121a787a3a07375a1a471a371a271) = box27686_20_gram1693_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a62184a02130321021a784939753615252a1a271a0519541503198a0a94097402130321021a752738073914354715371a271403121a787a3a07375a1a471a371a271 box27686_20_gram1693_run0_eq (box27686_20_gram1693_run32_eq)

def box27686_20_gram1693 : Tree 12 := .close 61 0x63b8b39898b6637596718671762186b996b8967561758671762121306320321021a761a576a2a271a62198402130321021a761a59571a271a62184a02130321021a784939753615252a1a271a0519541503198a0a94097402130321021a752738073914354715371a271403121a787a3a07375a1a471a371a271
private theorem box27686_20_gram1693_checked : box27686_20_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1692_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1693_run (by decide +kernel)

private def box27686_20_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1692_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271))).map Grid.toRows)
private def box27686_20_gram1694_run0 : Option (Grid 12) := box27686_20_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1694_run0_eq : (box27686_20_gram1692_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271)) = box27686_20_gram1694_run0 := by decide +kernel

private theorem box27686_20_gram1694_run : box27686_20_gram1692_right.bind (run row27686Orientation.signs 8 0x321021a7a271213032a721a7a371a271) = box27686_20_gram1694_run0 :=
  box27686_20_gram1694_run0_eq

def box27686_20_gram1694 : Tree 12 := .close 8 0x321021a7a271213032a721a7a371a271
private theorem box27686_20_gram1694_checked : box27686_20_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1692_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1694_run (by decide +kernel)

def box27686_20_gram1692 : Tree 12 := .split 10 0x21304371327043a732a75073a07275a1a3717031 1 10 (127490167093844) box27686_20_gram1693 box27686_20_gram1694
private theorem box27686_20_gram1692_checked : box27686_20_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1692_run box27686_20_gram1692_left_eq box27686_20_gram1692_right_eq box27686_20_gram1693_checked box27686_20_gram1694_checked

private def box27686_20_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1691_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_20_gram1695_run0 : Option (Grid 12) := box27686_20_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1695_run0_eq : (box27686_20_gram1691_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271)) = box27686_20_gram1695_run0 := by decide +kernel

private theorem box27686_20_gram1695_run : box27686_20_gram1691_right.bind (run row27686Orientation.signs 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271) = box27686_20_gram1695_run0 :=
  box27686_20_gram1695_run0_eq

def box27686_20_gram1695 : Tree 12 := .close 13 0x21a7a273a3722130321021a7a2712130321032a721a7a371a271
private theorem box27686_20_gram1695_checked : box27686_20_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1691_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1695_run (by decide +kernel)

def box27686_20_gram1691 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-35859546445317) box27686_20_gram1692 box27686_20_gram1695
private theorem box27686_20_gram1691_checked : box27686_20_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1681_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1691_run box27686_20_gram1691_left_eq box27686_20_gram1691_right_eq box27686_20_gram1692_checked box27686_20_gram1695_checked

def box27686_20_gram1681 : Tree 12 := .split 1 0xa471 3 7 (100747079824984) box27686_20_gram1682 box27686_20_gram1691
private theorem box27686_20_gram1681_checked : box27686_20_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1680_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1681_run box27686_20_gram1681_left_eq box27686_20_gram1681_right_eq box27686_20_gram1682_checked box27686_20_gram1691_checked

private def box27686_20_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1680_right.bind (run row27686Orientation.signs 11 0x2130327070a2a0515031534132a7a273504354a1a371))).map Grid.toRows)
private def box27686_20_gram1696_run0 : Option (Grid 12) := box27686_20_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1696_run0_eq : (box27686_20_gram1680_right.bind (run row27686Orientation.signs 11 0x2130327070a2a0515031534132a7a273504354a1a371)) = box27686_20_gram1696_run0 := by decide +kernel

private theorem box27686_20_gram1696_run : box27686_20_gram1680_right.bind (run row27686Orientation.signs 11 0x2130327070a2a0515031534132a7a273504354a1a371) = box27686_20_gram1696_run0 :=
  box27686_20_gram1696_run0_eq

private def box27686_20_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1696_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram1696_left : Option (Grid 12) := box27686_20_gram1696_leftRows.map Grid.ofRows
private theorem box27686_20_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1696_run0 0 0 3 7 (100747079824984) false = box27686_20_gram1696_left := by decide +kernel

private def box27686_20_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1696_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram1696_right : Option (Grid 12) := box27686_20_gram1696_rightRows.map Grid.ofRows
private theorem box27686_20_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1696_run0 0 0 3 7 (100747079824984) true = box27686_20_gram1696_right := by decide +kernel

private def box27686_20_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1696_left.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_20_gram1697_run0 : Option (Grid 12) := box27686_20_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1697_run0_eq : (box27686_20_gram1696_left.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a37232712130321032a721a7a273a3713271)) = box27686_20_gram1697_run0 := by decide +kernel

private theorem box27686_20_gram1697_run : box27686_20_gram1696_left.bind (run row27686Orientation.signs 14 0x10a3a372321021a7a273a37232712130321032a721a7a273a3713271) = box27686_20_gram1697_run0 :=
  box27686_20_gram1697_run0_eq

def box27686_20_gram1697 : Tree 12 := .close 14 0x10a3a372321021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_20_gram1697_checked : box27686_20_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1696_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1697_run (by decide +kernel)

private def box27686_20_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1696_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_20_gram1698_run0 : Option (Grid 12) := box27686_20_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1698_run0_eq : (box27686_20_gram1696_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_20_gram1698_run0 := by decide +kernel

private theorem box27686_20_gram1698_run : box27686_20_gram1696_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_20_gram1698_run0 :=
  box27686_20_gram1698_run0_eq

def box27686_20_gram1698 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_20_gram1698_checked : box27686_20_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1696_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1698_run (by decide +kernel)

def box27686_20_gram1696 : Tree 12 := .split 11 0x2130327070a2a0515031534132a7a273504354a1a371 3 7 (100747079824984) box27686_20_gram1697 box27686_20_gram1698
private theorem box27686_20_gram1696_checked : box27686_20_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1680_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1696_run box27686_20_gram1696_left_eq box27686_20_gram1696_right_eq box27686_20_gram1697_checked box27686_20_gram1698_checked

def box27686_20_gram1680 : Tree 12 := .split 3 0x327043717031 1 10 (138943994674910) box27686_20_gram1681 box27686_20_gram1696
theorem box27686_20_gram1680_checked : box27686_20_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1640_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1680_run box27686_20_gram1680_left_eq box27686_20_gram1680_right_eq box27686_20_gram1681_checked box27686_20_gram1696_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
